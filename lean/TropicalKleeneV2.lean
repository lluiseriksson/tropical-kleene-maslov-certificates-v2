/-!
================================================================================
TropicalKleeneV2.lean — Standalone Zero-Mathlib Lean 4.36.0 Formalization
Paper: ARR-2026-33RNAF4XQY9CXVXA v2
"Exact Tropical Kleene-Star Metric Geometry, Non-Asymptotic Maslov
 Dequantization Sandwiches, Critical-Edge Thresholds, and Assignment-Cycle
 Duality"

Author   : Lluis Eriksson (Independent Researcher, Östersund, Sweden)
License  : MIT
Toolchain: Lean 4.36.0, zero external imports (Init only), -DwarningAsError=true.
================================================================================
-/

namespace TropicalKleeneV2

/-!
================================================================================
PART 0: SELF-CONTAINED ALGEBRAIC FOUNDATIONS
        (`LinOrdAddCommGroup`, `QField`, `Trop G`, `TMat G n`, `Walk`)
================================================================================
-/

/-- Linearly ordered abelian group `(G, 0, +, -, ≤)` with constructive decidable order.
    Instantiated below on both `Int` and the quotient rational field `QField`. -/
class LinOrdAddCommGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  le : G → G → Prop
  decLe : DecidableRel le
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  le_refl : ∀ a : G, le a a
  le_trans : ∀ {a b c : G}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : G}, le a b → le b a → a = b
  le_total : ∀ a b : G, le a b ∨ le b a
  add_le_add_left : ∀ {a b : G}, le a b → ∀ c : G, le (add c a) (add c b)

namespace GAlg

variable {G : Type} [LinOrdAddCommGroup G]

def gZero : G := LinOrdAddCommGroup.zero
def gAdd (a b : G) : G := LinOrdAddCommGroup.add a b
def gNeg (a : G) : G := LinOrdAddCommGroup.neg a
def gSub (a b : G) : G := gAdd a (gNeg b)
def gLe (a b : G) : Prop := LinOrdAddCommGroup.le a b
def gLt (a b : G) : Prop := gLe a b ∧ a ≠ b

instance instDecGLe : DecidableRel (gLe (G := G)) := LinOrdAddCommGroup.decLe

def gMax (a b : G) : G := if gLe a b then b else a
def gMin (a b : G) : G := if gLe a b then a else b
def gAbs (a : G) : G := if gLe gZero a then a else gNeg a

def gNsmul : Nat → G → G
  | 0, _ => gZero
  | k + 1, a => gAdd a (gNsmul k a)

theorem gAdd_assoc (a b c : G) : gAdd (gAdd a b) c = gAdd a (gAdd b c) :=
  LinOrdAddCommGroup.add_assoc a b c

theorem gAdd_comm (a b : G) : gAdd a b = gAdd b a :=
  LinOrdAddCommGroup.add_comm a b

theorem gZero_add (a : G) : gAdd gZero a = a :=
  LinOrdAddCommGroup.zero_add a

theorem gAdd_zero (a : G) : gAdd a gZero = a := by
  rw [gAdd_comm, gZero_add]

theorem gAdd_left_neg (a : G) : gAdd (gNeg a) a = gZero :=
  LinOrdAddCommGroup.add_left_neg a

theorem gAdd_right_neg (a : G) : gAdd a (gNeg a) = gZero := by
  rw [gAdd_comm, gAdd_left_neg]

theorem gAdd_left_comm (a b c : G) : gAdd a (gAdd b c) = gAdd b (gAdd a c) := by
  rw [← gAdd_assoc, gAdd_comm a b, gAdd_assoc]

theorem gSub_self (a : G) : gSub a a = gZero := gAdd_right_neg a

theorem gAdd_cancel_left {a b c : G} (h : gAdd c a = gAdd c b) : a = b := by
  have h1 := congrArg (gAdd (gNeg c)) h
  rw [← gAdd_assoc, ← gAdd_assoc, gAdd_left_neg, gZero_add, gZero_add] at h1
  exact h1

theorem gNeg_zero : gNeg (gZero : G) = gZero := by
  apply gAdd_cancel_left (c := gZero)
  rw [gAdd_right_neg, gZero_add]

theorem gNeg_neg (a : G) : gNeg (gNeg a) = a := by
  apply gAdd_cancel_left (c := gNeg a)
  rw [gAdd_right_neg, gAdd_left_neg]

theorem gNeg_add (a b : G) : gNeg (gAdd a b) = gAdd (gNeg a) (gNeg b) := by
  apply gAdd_cancel_left (c := gAdd a b)
  rw [gAdd_right_neg]
  symm
  calc gAdd (gAdd a b) (gAdd (gNeg a) (gNeg b))
      = gAdd (gAdd a (gNeg a)) (gAdd b (gNeg b)) := by
          rw [gAdd_assoc, gAdd_left_comm b (gNeg a) (gNeg b), ← gAdd_assoc a (gNeg a)]
    _ = gZero := by rw [gAdd_right_neg, gAdd_right_neg, gZero_add]

instance instStdAssocGAdd : Std.Associative (α := G) gAdd := ⟨gAdd_assoc⟩
instance instStdCommGAdd : Std.Commutative (α := G) gAdd := ⟨gAdd_comm⟩

theorem gSub_tel (w1 w2 u1 u2 u3 : G) :
    gAdd (gSub (gAdd w1 u2) u1) (gSub (gAdd w2 u3) u2) = gSub (gAdd (gAdd w1 w2) u3) u1 := by
  unfold gSub
  calc gAdd (gAdd (gAdd w1 u2) (gNeg u1)) (gAdd (gAdd w2 u3) (gNeg u2))
      = gAdd (gAdd (gAdd (gAdd w1 w2) u3) (gNeg u1)) (gAdd u2 (gNeg u2)) := by ac_rfl
    _ = gAdd (gAdd (gAdd w1 w2) u3) (gNeg u1) := by rw [gAdd_right_neg, gAdd_zero]

theorem gSub_add_sub (a b c : G) : gAdd (gSub a b) (gSub b c) = gSub a c := by
  unfold gSub
  rw [gAdd_assoc, ← gAdd_assoc (gNeg b) b, gAdd_left_neg, gZero_add]

theorem gAdd_sub_cancel (a b : G) : gAdd (gSub a b) b = a := by
  unfold gSub
  rw [gAdd_assoc, gAdd_left_neg, gAdd_zero]

theorem gSub_add_cancel (a b : G) : gSub (gAdd a b) b = a := by
  unfold gSub
  rw [gAdd_assoc, gAdd_right_neg, gAdd_zero]

theorem gSub_zero (a : G) : gSub a gZero = a := by
  unfold gSub; rw [gNeg_zero, gAdd_zero]

theorem gZero_sub (a : G) : gSub gZero a = gNeg a := by
  unfold gSub; rw [gZero_add]

theorem gNeg_sub (a b : G) : gNeg (gSub a b) = gSub b a := by
  unfold gSub; rw [gNeg_add, gNeg_neg, gAdd_comm]

theorem gLe_refl (a : G) : gLe a a := LinOrdAddCommGroup.le_refl a

theorem gLe_trans {a b c : G} (h1 : gLe a b) (h2 : gLe b c) : gLe a c :=
  LinOrdAddCommGroup.le_trans h1 h2

theorem gLe_antisymm {a b : G} (h1 : gLe a b) (h2 : gLe b a) : a = b :=
  LinOrdAddCommGroup.le_antisymm h1 h2

theorem gLe_total (a b : G) : gLe a b ∨ gLe b a :=
  LinOrdAddCommGroup.le_total a b

theorem gAdd_le_add_left {a b : G} (h : gLe a b) (c : G) : gLe (gAdd c a) (gAdd c b) :=
  LinOrdAddCommGroup.add_le_add_left h c

theorem gAdd_le_add_right {a b : G} (h : gLe a b) (c : G) : gLe (gAdd a c) (gAdd b c) := by
  rw [gAdd_comm a c, gAdd_comm b c]
  exact gAdd_le_add_left h c

theorem gAdd_le_add {a b c d : G} (h1 : gLe a b) (h2 : gLe c d) : gLe (gAdd a c) (gAdd b d) :=
  gLe_trans (gAdd_le_add_right h1 c) (gAdd_le_add_left h2 b)

theorem gLe_of_add_le_add_left {a b c : G} (h : gLe (gAdd c a) (gAdd c b)) : gLe a b := by
  have h1 := gAdd_le_add_left h (gNeg c)
  rw [← gAdd_assoc, ← gAdd_assoc, gAdd_left_neg, gZero_add, gZero_add] at h1
  exact h1

theorem gLe_of_add_le_add_right {a b c : G} (h : gLe (gAdd a c) (gAdd b c)) : gLe a b := by
  rw [gAdd_comm a c, gAdd_comm b c] at h
  exact gLe_of_add_le_add_left h

theorem gNeg_le_neg {a b : G} (h : gLe a b) : gLe (gNeg b) (gNeg a) := by
  have h1 := gAdd_le_add_left h (gNeg a)
  rw [gAdd_left_neg] at h1
  have h2 := gAdd_le_add_right h1 (gNeg b)
  rw [gZero_add, gAdd_assoc, gAdd_right_neg, gAdd_zero] at h2
  exact h2

theorem gSub_le_sub {a b c d : G} (h1 : gLe a b) (h2 : gLe d c) : gLe (gSub a c) (gSub b d) :=
  gAdd_le_add h1 (gNeg_le_neg h2)

theorem gSub_nonneg {a b : G} : gLe gZero (gSub a b) ↔ gLe b a := by
  constructor
  · intro h
    have h1 := gAdd_le_add_right h b
    rw [gZero_add, gAdd_sub_cancel] at h1; exact h1
  · intro h
    have h1 := gAdd_le_add_right h (gNeg b)
    rw [gAdd_right_neg] at h1; exact h1

theorem gSub_nonpos {a b : G} : gLe (gSub a b) gZero ↔ gLe a b := by
  constructor
  · intro h
    have h1 := gAdd_le_add_right h b
    rw [gZero_add, gAdd_sub_cancel] at h1; exact h1
  · intro h
    have h1 := gAdd_le_add_right h (gNeg b)
    rw [gAdd_right_neg] at h1; exact h1

theorem gAdd_eq_add_of_le {a b c d : G} (h1 : gLe a b) (h2 : gLe c d)
    (heq : gAdd a c = gAdd b d) : a = b ∧ c = d := by
  have hba : gLe b a := by
    have hbd : gLe (gAdd b c) (gAdd b d) := gAdd_le_add_left h2 b
    rw [← heq] at hbd
    exact gLe_of_add_le_add_right hbd
  have hab : a = b := gLe_antisymm h1 hba
  subst hab
  exact ⟨rfl, gAdd_cancel_left heq⟩

theorem gLe_max_left (a b : G) : gLe a (gMax a b) := by
  unfold gMax; split
  · assumption
  · exact gLe_refl a

theorem gLe_max_right (a b : G) : gLe b (gMax a b) := by
  unfold gMax; split
  · exact gLe_refl b
  · next h => rcases gLe_total a b with h1 | h2; exact False.elim (h h1); exact h2

theorem gMax_le {a b c : G} (h1 : gLe a c) (h2 : gLe b c) : gLe (gMax a b) c := by
  unfold gMax; split <;> assumption

theorem gMax_comm (a b : G) : gMax a b = gMax b a :=
  gLe_antisymm (gMax_le (gLe_max_right b a) (gLe_max_left b a))
               (gMax_le (gLe_max_right a b) (gLe_max_left a b))

theorem gMax_assoc (a b c : G) : gMax (gMax a b) c = gMax a (gMax b c) :=
  gLe_antisymm
    (gMax_le (gMax_le (gLe_max_left a _) (gLe_trans (gLe_max_left b c) (gLe_max_right a _)))
             (gLe_trans (gLe_max_right b c) (gLe_max_right a _)))
    (gMax_le (gLe_trans (gLe_max_left a b) (gLe_max_left _ c))
             (gMax_le (gLe_trans (gLe_max_right a b) (gLe_max_left _ c)) (gLe_max_right _ c)))

theorem gMax_idem (a : G) : gMax a a = a :=
  gLe_antisymm (gMax_le (gLe_refl a) (gLe_refl a)) (gLe_max_left a a)

theorem gAdd_max_left (c a b : G) : gAdd c (gMax a b) = gMax (gAdd c a) (gAdd c b) :=
  gLe_antisymm
    (by unfold gMax; split
        · exact gLe_max_right _ _
        · exact gLe_max_left _ _)
    (gMax_le (gAdd_le_add_left (gLe_max_left a b) c) (gAdd_le_add_left (gLe_max_right a b) c))

theorem gAdd_max_right (a b c : G) : gAdd (gMax a b) c = gMax (gAdd a c) (gAdd b c) := by
  rw [gAdd_comm, gAdd_max_left, gAdd_comm c a, gAdd_comm c b]

theorem gNsmul_zero (a : G) : gNsmul 0 a = gZero := rfl
theorem gNsmul_succ (k : Nat) (a : G) : gNsmul (k + 1) a = gAdd a (gNsmul k a) := rfl
theorem gNsmul_one (a : G) : gNsmul 1 a = a := gAdd_zero a

theorem gNsmul_add (m n : Nat) (a : G) : gNsmul (m + n) a = gAdd (gNsmul m a) (gNsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_add, gNsmul_zero, gZero_add]
  | succ m ih => rw [Nat.succ_add, gNsmul_succ, ih, gNsmul_succ, gAdd_assoc]

theorem gNsmul_zero_val (k : Nat) : gNsmul k (gZero : G) = gZero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gNsmul_succ, ih, gZero_add]

theorem gNsmul_le_nsmul (k : Nat) {a b : G} (h : gLe a b) : gLe (gNsmul k a) (gNsmul k b) := by
  induction k with
  | zero => exact gLe_refl _
  | succ k ih => exact gAdd_le_add h ih

theorem gNsmul_mul (m n : Nat) (a : G) : gNsmul (m * n) a = gNsmul m (gNsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, Nat.add_comm, gNsmul_add, ih, gNsmul_succ]

theorem gNsmul_add_distrib (k : Nat) (a b : G) :
    gNsmul k (gAdd a b) = gAdd (gNsmul k a) (gNsmul k b) := by
  induction k with
  | zero => simp [gNsmul, gZero_add]
  | succ k ih =>
      rw [gNsmul_succ, ih, gNsmul_succ, gNsmul_succ, gAdd_assoc, gAdd_assoc]
      congr 1; exact gAdd_left_comm b (gNsmul k a) (gNsmul k b)

theorem gAbs_nonneg (a : G) : gLe gZero (gAbs a) := by
  unfold gAbs; split
  · assumption
  · next h =>
      rcases gLe_total gZero a with h1 | h2
      · exact False.elim (h h1)
      · have h3 := gNeg_le_neg h2; rw [gNeg_zero] at h3; exact h3

theorem gLe_abs_self (a : G) : gLe a (gAbs a) := by
  unfold gAbs; split
  · exact gLe_refl a
  · next h =>
      rcases gLe_total gZero a with h1 | h2
      · exact False.elim (h h1)
      · exact gLe_trans h2 (by have h3 := gNeg_le_neg h2; rw [gNeg_zero] at h3; exact h3)

theorem gNeg_le_abs (a : G) : gLe (gNeg a) (gAbs a) := by
  unfold gAbs; split
  · next h =>
      have h1 := gNeg_le_neg h; rw [gNeg_zero] at h1
      exact gLe_trans h1 h
  · exact gLe_refl _

theorem gAbs_le_of_bounds {a B : G} (h1 : gLe a B) (h2 : gLe (gNeg B) a) : gLe (gAbs a) B := by
  unfold gAbs; split
  · exact h1
  · have h3 := gNeg_le_neg h2; rw [gNeg_neg] at h3; exact h3

/-- Finite list sum in `G`. -/
def gListSum : List G → G
  | [] => gZero
  | x :: xs => gAdd x (gListSum xs)

theorem gListSum_append (l1 l2 : List G) :
    gListSum (l1 ++ l2) = gAdd (gListSum l1) (gListSum l2) := by
  induction l1 with
  | nil => simp [gListSum, gZero_add]
  | cons a as ih => simp only [List.cons_append, gListSum, ih, gAdd_assoc]

theorem gListSum_map_add {α : Type} (l : List α) (f h : α → G) :
    gListSum (l.map fun x => gAdd (f x) (h x)) = gAdd (gListSum (l.map f)) (gListSum (l.map h)) := by
  induction l with
  | nil => simp [gListSum, gZero_add]
  | cons a as ih =>
      simp only [List.map_cons, gListSum, ih]
      rw [gAdd_assoc, gAdd_assoc]; congr 1
      exact gAdd_left_comm (h a) (gListSum (as.map f)) (gListSum (as.map h))

theorem gListSum_map_const {α : Type} (l : List α) (c : G) :
    gListSum (l.map fun _ => c) = gNsmul l.length c := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp only [List.map_cons, List.length_cons, gListSum, ih, gNsmul_succ]

theorem gListSum_map_le {α : Type} (l : List α) (f h : α → G)
    (hle : ∀ x ∈ l, gLe (f x) (h x)) :
    gLe (gListSum (l.map f)) (gListSum (l.map h)) := by
  induction l with
  | nil => exact gLe_refl _
  | cons a as ih =>
      simp only [List.map_cons, gListSum]
      exact gAdd_le_add (hle a (List.mem_cons_self ..))
        (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)))

theorem gListSum_map_eq_implies_all_eq {α : Type} (l : List α) (f h : α → G)
    (hle : ∀ x ∈ l, gLe (f x) (h x))
    (heq : gListSum (l.map f) = gListSum (l.map h)) :
    ∀ x ∈ l, f x = h x := by
  induction l with
  | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      simp only [List.map_cons, gListSum] at heq
      have h1 : gLe (f a) (h a) := hle a (List.mem_cons_self ..)
      have h2 : gLe (gListSum (as.map f)) (gListSum (as.map h)) :=
        gListSum_map_le as f h (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      have ⟨ha, has⟩ := gAdd_eq_add_of_le h1 h2 heq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ha
      · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) has x htail

/-- Maximum of a non-empty list in `G`. -/
def gListMax (d : G) : List G → G
  | [] => d
  | [x] => x
  | x :: xs => gMax x (gListMax d xs)

theorem gLe_listMax {d : G} {l : List G} {x : G} (hx : x ∈ l) : gLe x (gListMax d l) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      cases as with
      | nil =>
          rcases List.mem_cons.mp hx with rfl | hnil
          · exact gLe_refl _
          · exact False.elim (List.not_mem_nil hnil)
      | cons b bs =>
          simp only [gListMax]
          rcases List.mem_cons.mp hx with rfl | htail
          · exact gLe_max_left _ _
          · exact gLe_trans (ih htail) (gLe_max_right _ _)

theorem gListMax_le {d b : G} {l : List G} (hne : l ≠ []) (hall : ∀ x ∈ l, gLe x b) :
    gLe (gListMax d l) b := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
      cases as with
      | nil => exact hall a (List.mem_cons_self ..)
      | cons c cs =>
          simp only [gListMax]
          exact gMax_le (hall a (List.mem_cons_self ..))
            (ih (by intro h; cases h) (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem gListMax_mem {d : G} {l : List G} (hne : l ≠ []) : gListMax d l ∈ l := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
      cases as with
      | nil => exact List.mem_cons_self ..
      | cons c cs =>
          simp only [gListMax, gMax]
          split
          · exact List.mem_cons_of_mem a (ih (by intro h; cases h))
          · exact List.mem_cons_self ..

/-- Minimum of a non-empty list in `G`. -/
def gListMin (d : G) : List G → G
  | [] => d
  | [x] => x
  | x :: xs => gMin x (gListMin d xs)

theorem gMin_le_left (a b : G) : gLe (gMin a b) a := by
  unfold gMin; split
  · exact gLe_refl a
  · next h => rcases gLe_total a b with h1 | h2; exact False.elim (h h1); exact h2

theorem gMin_le_right (a b : G) : gLe (gMin a b) b := by
  unfold gMin; split
  · assumption
  · exact gLe_refl b

theorem gLe_min {a b c : G} (h1 : gLe c a) (h2 : gLe c b) : gLe c (gMin a b) := by
  unfold gMin; split <;> assumption

theorem gListMin_le {d : G} {l : List G} {x : G} (hx : x ∈ l) : gLe (gListMin d l) x := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      cases as with
      | nil =>
          rcases List.mem_cons.mp hx with rfl | hnil
          · exact gLe_refl _
          · exact False.elim (List.not_mem_nil hnil)
      | cons b bs =>
          simp only [gListMin]
          rcases List.mem_cons.mp hx with rfl | htail
          · exact gMin_le_left _ _
          · exact gLe_trans (gMin_le_right _ _) (ih htail)

theorem gLe_listMin {d b : G} {l : List G} (hne : l ≠ []) (hall : ∀ x ∈ l, gLe b x) :
    gLe b (gListMin d l) := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
      cases as with
      | nil => exact hall a (List.mem_cons_self ..)
      | cons c cs =>
          simp only [gListMin]
          exact gLe_min (hall a (List.mem_cons_self ..))
            (ih (by intro h; cases h) (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem gListMin_mem {d : G} {l : List G} (hne : l ≠ []) : gListMin d l ∈ l := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
      cases as with
      | nil => exact List.mem_cons_self ..
      | cons c cs =>
          simp only [gListMin, gMin]
          split
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (ih (by intro h; cases h))

end GAlg

open GAlg

instance instLinOrdAddCommGroupInt : LinOrdAddCommGroup Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  le := (· ≤ ·)
  decLe := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c

/-! ### Self-Contained Quotient Rational Field `QField` (Zero Mathlib) -/

structure QRat where
  num : Int
  den : Nat
  hden : 0 < den

def QRat.eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def QRat.le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def QRat.add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩
def QRat.neg (a : QRat) : QRat := ⟨-a.num, a.den, a.hden⟩
def QRat.mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

instance (a b : QRat) : Decidable (QRat.eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (QRat.le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

private theorem QRat.eqv_refl (a : QRat) : QRat.eqv a a := rfl
private theorem QRat.eqv_symm {a b : QRat} (h : QRat.eqv a b) : QRat.eqv b a := h.symm
private theorem QRat.eqv_trans {a b c : QRat} (h1 : QRat.eqv a b) (h2 : QRat.eqv b c) : QRat.eqv a c := by
  unfold QRat.eqv at h1 h2 ⊢
  have hb : (b.den : Int) ≠ 0 := by have := b.hden; omega
  have h : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h

abbrev QField : Type := Quot QRat.eqv
abbrev QField.mk (r : QRat) : QField := Quot.mk QRat.eqv r
def QField.rat (n : Int) (d : Nat) (hd : 0 < d) : QField := QField.mk ⟨n, d, hd⟩
def QField.ofInt (z : Int) : QField := QField.rat z 1 (by omega)
def QField.ofNat (n : Nat) : QField := QField.ofInt (n : Int)

private def quotLift2 {α β γ : Sort _} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hs : ∀ a b1 b2, s b1 b2 → f a b1 = f a b2)
    (hr : ∀ a1 a2 b, r a1 a2 → f a1 b = f a2 b) :
    Quot r → Quot s → γ :=
  fun x y => Quot.lift (fun a => Quot.lift (f a) (hs a) y)
    (fun a1 a2 h => Quot.inductionOn y (fun b => hr a1 a2 b h)) x

def QField.add : QField → QField → QField :=
  quotLift2 (fun a b => QField.mk (QRat.add a b))
    (fun a b1 b2 h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have t1 : a.num * ↑b1.den * (↑a.den * ↑b2.den) = a.num * ↑b2.den * (↑a.den * ↑b1.den) := by ac_rfl
      have t2 : b1.num * ↑a.den * (↑a.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a.den * ↑a.den) := by ac_rfl
      have t3 : b2.num * ↑a.den * (↑a.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a.den * ↑a.den) := by ac_rfl
      rw [t1, t2, t3, h])
    (fun a1 a2 b h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have t1 : a1.num * ↑b.den * (↑a2.den * ↑b.den) = (a1.num * ↑a2.den) * (↑b.den * ↑b.den) := by ac_rfl
      have t2 : a2.num * ↑b.den * (↑a1.den * ↑b.den) = (a2.num * ↑a1.den) * (↑b.den * ↑b.den) := by ac_rfl
      have t3 : b.num * ↑a1.den * (↑a2.den * ↑b.den) = b.num * ↑a2.den * (↑a1.den * ↑b.den) := by ac_rfl
      rw [t1, t2, t3, h])

def QField.neg : QField → QField :=
  Quot.lift (fun a => QField.mk (QRat.neg a))
    (fun a b h => by apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.neg; rw [Int.neg_mul, Int.neg_mul, h])

def QField.sub (x y : QField) : QField := QField.add x (QField.neg y)

def QField.mul : QField → QField → QField :=
  quotLift2 (fun a b => QField.mk (QRat.mul a b))
    (fun a b1 b2 h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.mul; simp only [Int.natCast_mul]
      calc a.num * b1.num * (↑a.den * ↑b2.den) = (b1.num * ↑b2.den) * (a.num * ↑a.den) := by ac_rfl
        _ = (b2.num * ↑b1.den) * (a.num * ↑a.den) := by rw [h]
        _ = a.num * b2.num * (↑a.den * ↑b1.den) := by ac_rfl)
    (fun a1 a2 b h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.mul; simp only [Int.natCast_mul]
      calc a1.num * b.num * (↑a2.den * ↑b.den) = (a1.num * ↑a2.den) * (b.num * ↑b.den) := by ac_rfl
        _ = (a2.num * ↑a1.den) * (b.num * ↑b.den) := by rw [h]
        _ = a2.num * b.num * (↑a1.den * ↑b.den) := by ac_rfl)

private theorem qrat_le_wd_right (a b1 b2 : QRat) (h : QRat.eqv b1 b2) : QRat.le a b1 ↔ QRat.le a b2 := by
  unfold QRat.eqv at h; unfold QRat.le
  have hb1 : (0 : Int) < b1.den := by have := b1.hden; omega
  have hb2 : (0 : Int) < b2.den := by have := b2.hden; omega
  constructor
  · intro hle
    have hm : (a.num * ↑b2.den) * ↑b1.den ≤ (b2.num * ↑a.den) * ↑b1.den := by
      calc (a.num * ↑b2.den) * ↑b1.den = (a.num * ↑b1.den) * ↑b2.den := by ac_rfl
        _ ≤ (b1.num * ↑a.den) * ↑b2.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b1.num * ↑b2.den) * ↑a.den := by ac_rfl
        _ = (b2.num * ↑b1.den) * ↑a.den := by rw [h]
        _ = (b2.num * ↑a.den) * ↑b1.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm hb1
  · intro hle
    have hm : (a.num * ↑b1.den) * ↑b2.den ≤ (b1.num * ↑a.den) * ↑b2.den := by
      calc (a.num * ↑b1.den) * ↑b2.den = (a.num * ↑b2.den) * ↑b1.den := by ac_rfl
        _ ≤ (b2.num * ↑a.den) * ↑b1.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b2.num * ↑b1.den) * ↑a.den := by ac_rfl
        _ = (b1.num * ↑b2.den) * ↑a.den := by rw [← h]
        _ = (b1.num * ↑a.den) * ↑b2.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm hb2

private theorem qrat_le_wd_left (a1 a2 b : QRat) (h : QRat.eqv a1 a2) : QRat.le a1 b ↔ QRat.le a2 b := by
  unfold QRat.eqv at h; unfold QRat.le
  have ha1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have ha2 : (0 : Int) < a2.den := by have := a2.hden; omega
  constructor
  · intro hle
    have hm : (a2.num * ↑b.den) * ↑a1.den ≤ (b.num * ↑a2.den) * ↑a1.den := by
      calc (a2.num * ↑b.den) * ↑a1.den = (a2.num * ↑a1.den) * ↑b.den := by ac_rfl
        _ = (a1.num * ↑a2.den) * ↑b.den := by rw [← h]
        _ = (a1.num * ↑b.den) * ↑a2.den := by ac_rfl
        _ ≤ (b.num * ↑a1.den) * ↑a2.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b.num * ↑a2.den) * ↑a1.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm ha1
  · intro hle
    have hm : (a1.num * ↑b.den) * ↑a2.den ≤ (b.num * ↑a1.den) * ↑a2.den := by
      calc (a1.num * ↑b.den) * ↑a2.den = (a1.num * ↑a2.den) * ↑b.den := by ac_rfl
        _ = (a2.num * ↑a1.den) * ↑b.den := by rw [h]
        _ = (a2.num * ↑b.den) * ↑a1.den := by ac_rfl
        _ ≤ (b.num * ↑a2.den) * ↑a1.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b.num * ↑a1.den) * ↑a2.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm ha2

def QField.leBool : QField → QField → Bool :=
  quotLift2 (fun a b => decide (QRat.le a b))
    (fun a b1 b2 h => by
      have hi := qrat_le_wd_right a b1 b2 h
      cases hd1 : decide (QRat.le a b1) <;> cases hd2 : decide (QRat.le a b2)
      · rfl
      · exact False.elim ((of_decide_eq_false hd1) (hi.mpr (of_decide_eq_true hd2)))
      · exact False.elim ((of_decide_eq_false hd2) (hi.mp (of_decide_eq_true hd1)))
      · rfl)
    (fun a1 a2 b h => by
      have hi := qrat_le_wd_left a1 a2 b h
      cases hd1 : decide (QRat.le a1 b) <;> cases hd2 : decide (QRat.le a2 b)
      · rfl
      · exact False.elim ((of_decide_eq_false hd1) (hi.mpr (of_decide_eq_true hd2)))
      · exact False.elim ((of_decide_eq_false hd2) (hi.mp (of_decide_eq_true hd1)))
      · rfl)

def QField.le (x y : QField) : Prop := QField.leBool x y = true

instance instDecQFieldLe : DecidableRel QField.le :=
  fun x y => inferInstanceAs (Decidable (QField.leBool x y = true))

instance : Zero QField := ⟨QField.ofInt 0⟩
instance : One QField := ⟨QField.ofInt 1⟩
instance : Add QField := ⟨QField.add⟩
instance : Neg QField := ⟨QField.neg⟩
instance : Sub QField := ⟨QField.sub⟩
instance : Mul QField := ⟨QField.mul⟩
instance : LE QField := ⟨QField.le⟩

def QField.pow (x : QField) : Nat → QField
  | 0 => 1
  | n + 1 => QField.pow x n * x

private theorem q_le_mk_iff (a b : QRat) : QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) ↔ QRat.le a b := by
  unfold QField.le QField.leBool
  exact decide_eq_true_iff

theorem q_add_assoc (x y z : QField) : (x + y) + z = x + (y + z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.add; simp only [Int.natCast_mul, Int.add_mul]
    have e1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) = a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have e2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) = b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have e3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) = c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    omega

theorem q_add_comm (x y : QField) : x + y = y + x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    apply Quot.sound; unfold QRat.eqv QRat.add; simp only [Int.natCast_mul, Int.add_mul]
    have e1 : a.num * ↑b.den * (↑b.den * ↑a.den) = a.num * ↑b.den * (↑a.den * ↑b.den) := by ac_rfl
    have e2 : b.num * ↑a.den * (↑b.den * ↑a.den) = b.num * ↑a.den * (↑a.den * ↑b.den) := by ac_rfl
    omega

theorem q_zero_add (x : QField) : (0 : QField) + x = x :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.add; simp

theorem q_add_zero (x : QField) : x + (0 : QField) = x := by rw [q_add_comm, q_zero_add]

theorem q_add_left_neg (x : QField) : (-x) + x = (0 : QField) :=
  Quot.inductionOn x fun a => by
    apply Quot.sound; unfold QRat.eqv QRat.add QRat.neg
    simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul]; omega

theorem q_mul_assoc (x y z : QField) : (x * y) * z = x * (y * z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.mul; simp only [Int.natCast_mul]; ac_rfl

theorem q_mul_comm (x y : QField) : x * y = y * x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    apply Quot.sound; unfold QRat.eqv QRat.mul; simp only [Int.natCast_mul]; ac_rfl

theorem q_one_mul (x : QField) : (1 : QField) * x = x :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_mul_one (x : QField) : x * (1 : QField) = x := by rw [q_mul_comm, q_one_mul]

theorem q_mul_add (x y z : QField) : x * (y + z) = x * y + x * z :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have e1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    have e2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    omega

theorem q_add_mul (x y z : QField) : (x + y) * z = x * z + y * z := by
  rw [q_mul_comm, q_mul_add, q_mul_comm z x, q_mul_comm z y]

theorem q_zero_mul (x : QField) : (0 : QField) * x = 0 :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_mul_zero (x : QField) : x * (0 : QField) = 0 := by rw [q_mul_comm, q_zero_mul]

instance : Std.Associative (α := QField) (· + ·) := ⟨q_add_assoc⟩
instance : Std.Commutative (α := QField) (· + ·) := ⟨q_add_comm⟩
instance : Std.Associative (α := QField) (· * ·) := ⟨q_mul_assoc⟩
instance : Std.Commutative (α := QField) (· * ·) := ⟨q_mul_comm⟩

instance instLinOrdAddCommGroupQField : LinOrdAddCommGroup QField where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  le := QField.le
  decLe := instDecQFieldLe
  add_assoc := q_add_assoc
  add_comm := q_add_comm
  zero_add := q_zero_add
  add_left_neg := q_add_left_neg
  le_refl := fun x => Quot.inductionOn x fun a => (q_le_mk_iff a a).mpr (Int.le_refl _)
  le_trans := fun {x y z} =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
      rw [q_le_mk_iff, q_le_mk_iff, q_le_mk_iff]; unfold QRat.le
      intro h1 h2
      have hb : (0 : Int) < b.den := by have := b.hden; omega
      have ha : (0 : Int) < a.den := by have := a.hden; omega
      have hc : (0 : Int) < c.den := by have := c.hden; omega
      have hm : (a.num * ↑c.den) * ↑b.den ≤ (c.num * ↑a.den) * ↑b.den := by
        calc (a.num * ↑c.den) * ↑b.den = (a.num * ↑b.den) * ↑c.den := by ac_rfl
          _ ≤ (b.num * ↑a.den) * ↑c.den := Int.mul_le_mul_of_nonneg_right h1 (by omega)
          _ = (b.num * ↑c.den) * ↑a.den := by ac_rfl
          _ ≤ (c.num * ↑b.den) * ↑a.den := Int.mul_le_mul_of_nonneg_right h2 (by omega)
          _ = (c.num * ↑a.den) * ↑b.den := by ac_rfl
      exact Int.le_of_mul_le_mul_right hm hb
  le_antisymm := fun {x y} =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
      rw [q_le_mk_iff, q_le_mk_iff]; unfold QRat.le
      intro h1 h2; apply Quot.sound; unfold QRat.eqv; omega
  le_total := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
      rw [q_le_mk_iff, q_le_mk_iff]; unfold QRat.le; exact Int.le_total _ _
  add_le_add_left := fun {x y} h z =>
    Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z fun c => by
      intro h1
      rw [q_le_mk_iff] at h1
      change QField.le (QField.mk (QRat.add c a)) (QField.mk (QRat.add c b))
      rw [q_le_mk_iff]; unfold QRat.le at h1; unfold QRat.le QRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by have := c.hden; exact Int.mul_nonneg (by omega) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_right h1 hcc
      have e1 : c.num * ↑a.den * (↑c.den * ↑b.den) = c.num * ↑b.den * (↑c.den * ↑a.den) := by ac_rfl
      have e2 : a.num * ↑c.den * (↑c.den * ↑b.den) = a.num * ↑b.den * (↑c.den * ↑c.den) := by ac_rfl
      have e3 : b.num * ↑c.den * (↑c.den * ↑a.den) = b.num * ↑a.den * (↑c.den * ↑c.den) := by ac_rfl
      rw [e1, e2, e3]; omega)) h

theorem q_mul_nonneg {x y : QField} (hx : (0 : QField) ≤ x) (hy : (0 : QField) ≤ y) :
    (0 : QField) ≤ x * y := by
  revert hx hy
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
  change QField.le (Quot.mk QRat.eqv ⟨0, 1, _⟩) (Quot.mk QRat.eqv a) →
         QField.le (Quot.mk QRat.eqv ⟨0, 1, _⟩) (Quot.mk QRat.eqv b) →
         QField.le (Quot.mk QRat.eqv ⟨0, 1, _⟩) (Quot.mk QRat.eqv (QRat.mul a b))
  rw [q_le_mk_iff, q_le_mk_iff, q_le_mk_iff]; unfold QRat.le QRat.mul
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg

theorem q_add_right_neg (x : QField) : x + (-x) = (0 : QField) := by
  rw [q_add_comm, q_add_left_neg]

theorem q_mul_le_mul_of_nonneg_left {x y z : QField} (h : x ≤ y) (hz : (0 : QField) ≤ z) :
    z * x ≤ z * y := by
  have hsub : (0 : QField) ≤ gSub y x := (gSub_nonneg (G := QField)).mpr h
  have hprod : (0 : QField) ≤ z * gSub y x := q_mul_nonneg hz hsub
  have heq : z * gSub y x = gSub (z * y) (z * x) := by
    change z * (y + -x) = z * y + -(z * x)
    rw [q_mul_add]
    congr 1
    apply gAdd_cancel_left (c := z * x)
    change z * x + z * (-x) = z * x + -(z * x)
    rw [← q_mul_add, q_add_right_neg, q_mul_zero, q_add_right_neg]
  rw [heq] at hprod
  exact (gSub_nonneg (G := QField)).mp hprod

theorem q_mul_le_mul_of_nonneg_right {x y z : QField} (h : x ≤ y) (hz : (0 : QField) ≤ z) :
    x * z ≤ y * z := by
  rw [q_mul_comm x z, q_mul_comm y z]; exact q_mul_le_mul_of_nonneg_left h hz

/-! ### Tropical Max-Plus Semiring `Trop G := Option G`, Matrices & Walks -/

/-- Tropical max-plus semiring `G ∪ {-∞}` (`none` = `-∞`, `some a` = finite `a ∈ G`). -/
abbrev Trop (G : Type) := Option G

namespace Trop

variable {G : Type} [LinOrdAddCommGroup G]

def tBot : Trop G := none
def tOne : Trop G := some gZero

def tAdd (x y : Trop G) : Trop G :=
  match x, y with
  | none, y => y
  | x, none => x
  | some a, some b => some (gMax a b)

def tMul (x y : Trop G) : Trop G :=
  match x, y with
  | some a, some b => some (gAdd a b)
  | _, _ => none

def tLe (x y : Trop G) : Prop :=
  match x, y with
  | none, _ => True
  | some _, none => False
  | some a, some b => gLe a b

instance instDecTLe : DecidableRel (tLe (G := G))
  | none, _ => isTrue trivial
  | some _, none => isFalse (fun h => h)
  | some a, some b => instDecGLe a b

theorem tLe_refl (x : Trop G) : tLe x x := by
  cases x with | none => trivial | some a => exact gLe_refl a

theorem tLe_trans {x y z : Trop G} (h1 : tLe x y) (h2 : tLe y z) : tLe x z := by
  cases x with
  | none => trivial
  | some a =>
      cases y with
      | none => exact False.elim h1
      | some b =>
          cases z with
          | none => exact False.elim h2
          | some c => exact gLe_trans h1 h2

theorem tLe_antisymm {x y : Trop G} (h1 : tLe x y) (h2 : tLe y x) : x = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim h2
  · exact False.elim h1
  · exact congrArg some (gLe_antisymm h1 h2)

theorem tBot_le (x : Trop G) : tLe tBot x := trivial

theorem tAdd_comm (x y : Trop G) : tAdd x y = tAdd y x := by
  cases x <;> cases y <;> simp [tAdd, gMax_comm]

theorem tAdd_assoc (x y z : Trop G) : tAdd (tAdd x y) z = tAdd x (tAdd y z) := by
  cases x <;> cases y <;> cases z <;> simp [tAdd, gMax_assoc]

theorem tAdd_idem (x : Trop G) : tAdd x x = x := by
  cases x <;> simp [tAdd, gMax_idem]

theorem tBot_add (x : Trop G) : tAdd tBot x = x := rfl
theorem tAdd_bot (x : Trop G) : tAdd x tBot = x := by cases x <;> rfl

theorem tMul_comm (x y : Trop G) : tMul x y = tMul y x := by
  cases x <;> cases y <;> simp [tMul, gAdd_comm]

theorem tMul_assoc (x y z : Trop G) : tMul (tMul x y) z = tMul x (tMul y z) := by
  cases x <;> cases y <;> cases z <;> simp [tMul, gAdd_assoc]

theorem tOne_mul (x : Trop G) : tMul tOne x = x := by
  cases x <;> simp [tMul, tOne, gZero_add]

theorem tMul_one (x : Trop G) : tMul x tOne = x := by
  rw [tMul_comm, tOne_mul]

theorem tBot_mul (x : Trop G) : tMul tBot x = tBot := rfl
theorem tMul_bot (x : Trop G) : tMul x tBot = tBot := by cases x <;> rfl

theorem tMul_add_left (c x y : Trop G) : tMul c (tAdd x y) = tAdd (tMul c x) (tMul c y) := by
  cases c <;> cases x <;> cases y <;> simp [tMul, tAdd, gAdd_max_left]

theorem tMul_add_right (x y c : Trop G) : tMul (tAdd x y) c = tAdd (tMul x c) (tMul y c) := by
  rw [tMul_comm, tMul_add_left, tMul_comm c x, tMul_comm c y]

theorem tLe_add_left (x y : Trop G) : tLe x (tAdd x y) := by
  cases x <;> cases y <;> simp [tAdd, tLe, gLe_refl, gLe_max_left]

theorem tLe_add_right (x y : Trop G) : tLe y (tAdd x y) := by
  rw [tAdd_comm]; exact tLe_add_left y x

theorem tAdd_le {x y z : Trop G} (h1 : tLe x z) (h2 : tLe y z) : tLe (tAdd x y) z := by
  cases x <;> cases y <;> cases z <;> simp [tAdd, tLe] at h1 h2 ⊢ <;>
    first | exact h1 | exact h2 | exact gMax_le h1 h2

theorem tAdd_le_add {x1 x2 y1 y2 : Trop G} (hx : tLe x1 x2) (hy : tLe y1 y2) :
    tLe (tAdd x1 y1) (tAdd x2 y2) :=
  tAdd_le (tLe_trans hx (tLe_add_left x2 y2)) (tLe_trans hy (tLe_add_right x2 y2))

theorem tMul_le_mul {x1 x2 y1 y2 : Trop G} (hx : tLe x1 x2) (hy : tLe y1 y2) :
    tLe (tMul x1 y1) (tMul x2 y2) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [tMul, tLe] at hx hy ⊢
  exact gAdd_le_add hx hy

/-- Finite tropical sum `⨁` over a list. -/
def tSum : List (Trop G) → Trop G
  | [] => tBot
  | x :: xs => tAdd x (tSum xs)

theorem tLe_tSum {l : List (Trop G)} {x : Trop G} (hx : x ∈ l) : tLe x (tSum l) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      simp only [tSum]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact tLe_add_left _ _
      · exact tLe_trans (ih htail) (tLe_add_right _ _)

theorem tSum_le {l : List (Trop G)} {b : Trop G} (hall : ∀ x ∈ l, tLe x b) : tLe (tSum l) b := by
  induction l with
  | nil => exact tBot_le b
  | cons a as ih =>
      exact tAdd_le (hall a (List.mem_cons_self ..)) (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem tSum_eq_some_exists {l : List (Trop G)} {w : G} (h : tSum l = some w) :
    some w ∈ l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
      simp only [tSum] at h
      cases a with
      | none => exact List.mem_cons_of_mem none (ih h)
      | some u =>
          cases hs : tSum as with
          | none =>
              rw [hs] at h; simp only [tAdd] at h; cases h; exact List.mem_cons_self ..
          | some v =>
              rw [hs] at h; simp only [tAdd, gMax] at h
              split at h
              · cases h; exact List.mem_cons_of_mem (some u) (ih hs)
              · cases h; exact List.mem_cons_self ..

theorem tSum_map_mul_left {α : Type} (l : List α) (c : Trop G) (f : α → Trop G) :
    tMul c (tSum (l.map f)) = tSum (l.map fun x => tMul c (f x)) := by
  induction l with
  | nil => exact tMul_bot c
  | cons a as ih => simp only [List.map_cons, tSum, tMul_add_left, ih]

theorem tSum_map_mul_right {α : Type} (l : List α) (f : α → Trop G) (c : Trop G) :
    tMul (tSum (l.map f)) c = tSum (l.map fun x => tMul (f x) c) := by
  induction l with
  | nil => exact tBot_mul c
  | cons a as ih => simp only [List.map_cons, tSum, tMul_add_right, ih]

theorem tSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Trop G) :
    tSum (la.map fun a => tSum (lb.map fun b => f a b)) =
    tSum (lb.map fun b => tSum (la.map fun a => f a b)) := by
  apply tLe_antisymm
  · apply tSum_le; intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    apply tSum_le; intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact tLe_trans (tLe_tSum (List.mem_map.mpr ⟨a, ha, rfl⟩))
                    (tLe_tSum (List.mem_map.mpr ⟨b, hb, rfl⟩))
  · apply tSum_le; intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    apply tSum_le; intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact tLe_trans (tLe_tSum (List.mem_map.mpr ⟨b, hb, rfl⟩))
                    (tLe_tSum (List.mem_map.mpr ⟨a, ha, rfl⟩))

end Trop

open Trop

/-- Complete list of all `Fin n` elements `[0, 1, ..., n - 1]`. -/
def finList (n : Nat) : List (Fin n) :=
  (List.range n).pmap (fun k hk => ⟨k, hk⟩) (fun _ h => List.mem_range.mp h)

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  unfold finList
  rw [List.mem_pmap]
  exact ⟨i.val, List.mem_range.mpr i.isLt, by cases i; rfl⟩

theorem finList_length (n : Nat) : (finList n).length = n := by
  unfold finList; rw [List.length_pmap, List.length_range]

theorem finList_ne_nil {n : Nat} (hn : 0 < n) : finList n ≠ [] := by
  intro h; have hlen := congrArg List.length h; rw [finList_length] at hlen; simp at hlen; omega

/-! ### Tropical Matrices, Powers, Kleene Star, and Directed Walks -/

abbrev TMat (G : Type) (n : Nat) := Fin n → Fin n → Trop G
abbrev TVec (G : Type) (n : Nat) := Fin n → G

def tMatId {G : Type} [LinOrdAddCommGroup G] (n : Nat) : TMat G n :=
  fun i j => if i = j then tOne else tBot

def tMatMul {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A B : TMat G n) : TMat G n :=
  fun i j => tSum ((finList n).map fun k => tMul (A i k) (B k j))

def tMatAdd {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A B : TMat G n) : TMat G n :=
  fun i j => tAdd (A i j) (B i j)

def tMatLe {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A B : TMat G n) : Prop :=
  ∀ i j : Fin n, tLe (A i j) (B i j)

def tMatPow {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) : Nat → TMat G n
  | 0 => tMatId n
  | k + 1 => tMatMul A (tMatPow A k)

def tMatVec {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) (v : TVec G n) :
    Fin n → Trop G :=
  fun i => tSum ((finList n).map fun j => tMul (A i j) (some (v j)))

/-- Kleene star `A* = ⨁_{k=0}^{n-1} A^{⊗k}` (`tBot` if `n = 0`). -/
def kleeneStar {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) : TMat G n :=
  fun i j => tSum ((List.range n).map fun k => tMatPow A k i j)

/-- Kleene plus `A+ = ⨁_{k=1}^{n} A^{⊗k}`. -/
def kleenePlus {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) : TMat G n :=
  fun i j => tSum ((List.range n).map fun k => tMatPow A (k + 1) i j)

/-- Directed walk starting at `start : Fin n` following vertex step list `steps : List (Fin n)`. -/
def walkEnd {n : Nat} (start : Fin n) : List (Fin n) → Fin n
  | [] => start
  | v :: vs => walkEnd v vs

def walkEdges {n : Nat} (start : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | v :: vs => (start, v) :: walkEdges v vs

def walkWeight {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n)
    (start : Fin n) : List (Fin n) → Trop G
  | [] => tOne
  | v :: vs => tMul (A start v) (walkWeight A v vs)

theorem walkEnd_append {n : Nat} (s : Fin n) (w1 w2 : List (Fin n)) :
    walkEnd s (w1 ++ w2) = walkEnd (walkEnd s w1) w2 := by
  induction w1 generalizing s with
  | nil => rfl
  | cons v vs ih => exact ih v

theorem walkEdges_append {n : Nat} (s : Fin n) (w1 w2 : List (Fin n)) :
    walkEdges s (w1 ++ w2) = walkEdges s w1 ++ walkEdges (walkEnd s w1) w2 := by
  induction w1 generalizing s with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append, walkEdges, walkEnd, ih]

theorem walkWeight_append {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n)
    (s : Fin n) (w1 w2 : List (Fin n)) :
    walkWeight A s (w1 ++ w2) = tMul (walkWeight A s w1) (walkWeight A (walkEnd s w1) w2) := by
  induction w1 generalizing s with
  | nil => simp [walkWeight, walkEnd, tOne_mul]
  | cons v vs ih => simp only [List.cons_append, walkWeight, walkEnd, ih, tMul_assoc]

theorem walkWeight_le_tMatPow {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (i : Fin n) (steps : List (Fin n)) :
    tLe (walkWeight A i steps) (tMatPow A steps.length i (walkEnd i steps)) := by
  induction steps generalizing i with
  | nil => simp only [walkWeight, walkEnd, List.length_nil, tMatPow, tMatId, ite_true]; exact tLe_refl _
  | cons v vs ih =>
      simp only [walkWeight, walkEnd, List.length_cons, tMatPow, tMatMul]
      have hstep := tMul_le_mul (tLe_refl (A i v)) (ih v)
      exact tLe_trans hstep (tLe_tSum (List.mem_map.mpr ⟨v, mem_finList v, rfl⟩))

theorem tMatPow_eq_some_exists_walk {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (k : Nat) (i j : Fin n) (w : G)
    (h : tMatPow A k i j = some w) :
    ∃ steps : List (Fin n), steps.length = k ∧ walkEnd i steps = j ∧ walkWeight A i steps = some w := by
  induction k generalizing i w with
  | zero =>
      simp only [tMatPow, tMatId] at h
      split at h
      · next heq =>
          subst heq; cases h; exact ⟨[], rfl, rfl, rfl⟩
      · cases h
  | succ k ih =>
      simp only [tMatPow, tMatMul] at h
      have hmem := tSum_eq_some_exists h
      rcases List.mem_map.mp hmem with ⟨v, _, hmul⟩
      cases ha : A i v with
      | none => rw [ha] at hmul; cases hmul
      | some a =>
          cases hb : tMatPow A k v j with
          | none => rw [ha, hb] at hmul; cases hmul
          | some b =>
              rw [ha, hb] at hmul
              rcases ih v b hb with ⟨vs, hlen, hend, hwt⟩
              refine ⟨v :: vs, by simp [hlen], hend, ?_⟩
              simp only [walkWeight, ha, hwt]; exact hmul

/-!
================================================================================
PILLAR 1: MAX-PLUS SEMIRING, POTENTIAL TELESCOPING, COLLATZ-WIELANDT DUALITY,
          KLEENE STAR STABILIZATION, QUOTIENT METRIC & HILBERT BOUNDS (Thms 1-6)
================================================================================
-/

theorem tMatMul_assoc {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A B C : TMat G n) (i j : Fin n) :
    tMatMul (tMatMul A B) C i j = tMatMul A (tMatMul B C) i j := by
  simp only [tMatMul]
  calc tSum ((finList n).map fun k => tMul (tSum ((finList n).map fun m => tMul (A i m) (B m k))) (C k j))
      = tSum ((finList n).map fun k => tSum ((finList n).map fun m => tMul (tMul (A i m) (B m k)) (C k j))) := by
          congr 1; apply List.map_congr_left; intro k _; exact tSum_map_mul_right _ _ _
    _ = tSum ((finList n).map fun m => tSum ((finList n).map fun k => tMul (tMul (A i m) (B m k)) (C k j))) :=
          tSum_swap _ _ _
    _ = tSum ((finList n).map fun m => tSum ((finList n).map fun k => tMul (A i m) (tMul (B m k) (C k j)))) := by
          congr 1; apply List.map_congr_left; intro m _; congr 1; apply List.map_congr_left; intro k _; exact tMul_assoc _ _ _
    _ = tSum ((finList n).map fun m => tMul (A i m) (tSum ((finList n).map fun k => tMul (B m k) (C k j)))) := by
          congr 1; apply List.map_congr_left; intro m _; exact (tSum_map_mul_left _ _ _).symm

theorem tMatMul_id_left {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) (i j : Fin n) :
    tMatMul (tMatId n) A i j = A i j := by
  apply tLe_antisymm
  · apply tSum_le; intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    unfold tMatId; split
    · next h => subst h; rw [tOne_mul]; exact tLe_refl _
    · rw [tBot_mul]; exact tBot_le _
  · have hmem : tMul (tMatId n i i) (A i j) ∈ (finList n).map fun k => tMul (tMatId n i k) (A k j) :=
      List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
    have h1 := tLe_tSum hmem
    simp only [tMatId, ite_true, tOne_mul] at h1; exact h1

theorem tMatMul_le_mul {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    {A1 A2 B1 B2 : TMat G n} (hA : tMatLe A1 A2) (hB : tMatLe B1 B2) :
    tMatLe (tMatMul A1 B1) (tMatMul A2 B2) := by
  intro i j
  apply tSum_le; intro x hx
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  exact tLe_trans (tMul_le_mul (hA i k) (hB k j))
                  (tLe_tSum (List.mem_map.mpr ⟨k, hk, rfl⟩))

theorem tMatPow_add {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (a b : Nat) (i j : Fin n) :
    tMatPow A (a + b) i j = tMatMul (tMatPow A a) (tMatPow A b) i j := by
  induction a generalizing i with
  | zero => rw [Nat.zero_add]; exact (tMatMul_id_left (tMatPow A b) i j).symm
  | succ a ih =>
      rw [Nat.succ_add]
      show tMatMul A (tMatPow A (a + b)) i j = tMatMul (tMatMul A (tMatPow A a)) (tMatPow A b) i j
      rw [tMatMul_assoc]
      change tSum ((finList n).map fun k => tMul (A i k) (tMatPow A (a + b) k j)) =
             tSum ((finList n).map fun k => tMul (A i k) (tMatMul (tMatPow A a) (tMatPow A b) k j))
      congr 1; apply List.map_congr_left; intro k _; rw [ih k]

/-- Theorem 1 (Idempotent Tropical Semiring & Matrix Algebra over ANY `LinOrdAddCommGroup G`):
    (i) Complete idempotent commutative semiring laws (`tAdd` assoc/comm/idem/bot, `tMul` assoc/comm/one/bot,
        left & right distributivity, and order monotonicity of both operations);
    (ii) Matrix multiplication associativity, monotonicity, and power law `A^{⊗(a+b)} = A^{⊗a} ⊗ A^{⊗b}`. -/
theorem thm01_trop_idempotent_semiring_and_monotone {G : Type} [LinOrdAddCommGroup G] :
    (∀ x y z : Trop G,
      tAdd (tAdd x y) z = tAdd x (tAdd y z) ∧
      tAdd x y = tAdd y x ∧
      tAdd x x = x ∧
      tAdd tBot x = x ∧
      tMul (tMul x y) z = tMul x (tMul y z) ∧
      tMul x y = tMul y x ∧
      tMul tOne x = x ∧
      tMul tBot x = tBot ∧
      tMul x (tAdd y z) = tAdd (tMul x y) (tMul x z) ∧
      tMul (tAdd x y) z = tAdd (tMul x z) (tMul y z)) ∧
    (∀ x1 x2 y1 y2 : Trop G, tLe x1 x2 → tLe y1 y2 →
      tLe (tAdd x1 y1) (tAdd x2 y2) ∧ tLe (tMul x1 y1) (tMul x2 y2)) ∧
    (∀ (n : Nat) (A B C : TMat G n) (a b : Nat) (i j : Fin n),
      tMatMul (tMatMul A B) C i j = tMatMul A (tMatMul B C) i j ∧
      tMatPow A (a + b) i j = tMatMul (tMatPow A a) (tMatPow A b) i j) ∧
    (∀ (n : Nat) (A1 A2 B1 B2 : TMat G n), tMatLe A1 A2 → tMatLe B1 B2 →
      tMatLe (tMatMul A1 B1) (tMatMul A2 B2)) :=
  ⟨fun x y z => ⟨tAdd_assoc x y z, tAdd_comm x y, tAdd_idem x, tBot_add x,
                 tMul_assoc x y z, tMul_comm x y, tOne_mul x, tBot_mul x,
                 tMul_add_left x y z, tMul_add_right x y z⟩,
   fun _ _ _ _ hx hy => ⟨tAdd_le_add hx hy, tMul_le_mul hx hy⟩,
   fun _ A B C a b i j => ⟨tMatMul_assoc A B C i j, tMatPow_add A a b i j⟩,
   fun _ _ _ _ _ hA hB => tMatMul_le_mul hA hB⟩

/-- Theorem 2 (Universal Walk Telescoping, Critical-Edge Tightness, and Critical-Subgraph Cycle Closure):
    Resolves v1's forward-dependency gap (Thms 2.1(b), 3.1(c), 4.1(b), 5.1(a)) up front over ANY `G`:
    Given potential `u : Fin n → G` and ceiling `μ : G` satisfying `A a b = some w → w + u b - u a ≤ μ`:
    (i) Every finite walk `W` of length `L` from `i` to `j` obeys `wt + u j - u i ≤ L • μ`;
    (ii) Every finite closed walk `W` of length `L` obeys `wt ≤ L • μ`;
    (iii) If a closed walk `W` achieves equality `wt = L • μ`, then EVERY edge `(a, b) ∈ walkEdges i W`
          is tight (`A a b = some w` with `w + u b - u a = μ`);
    (iv) Conversely, EVERY closed walk whose edges are all tight (`w + u b - u a = μ`) achieves exact
         critical weight `wt = L • μ` — hence EVERY cycle formed from edges of `G^c(A)` is critical! -/
theorem thm02_walk_telescoping_and_critical_edge_potential {G : Type} [LinOrdAddCommGroup G]
    {n : Nat} (A : TMat G n) (u : TVec G n) (μ : G)
    (hpot : ∀ (a b : Fin n) (w : G), A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ) :
    (∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkWeight A i steps = some wt →
      gLe (gSub (gAdd wt (u (walkEnd i steps))) (u i)) (gNsmul steps.length μ)) ∧
    (∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkEnd i steps = i → walkWeight A i steps = some wt →
      gLe wt (gNsmul steps.length μ)) ∧
    (∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkEnd i steps = i → walkWeight A i steps = some wt → wt = gNsmul steps.length μ →
      ∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ) ∧
    (∀ (i : Fin n) (steps : List (Fin n)),
      walkEnd i steps = i →
      (∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ) →
      walkWeight A i steps = some (gNsmul steps.length μ)) := by
  -- Helper: telescoping weight + u(end) - u(start) = sum of edge reduced weights
  have hwalk_pot : ∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkWeight A i steps = some wt →
      gLe (gSub (gAdd wt (u (walkEnd i steps))) (u i)) (gNsmul steps.length μ) := by
    intro i steps
    induction steps generalizing i with
    | nil =>
        intro wt hwt; cases hwt
        simp only [walkEnd, List.length_nil, gNsmul_zero, gZero_add, gSub_self]
        exact gLe_refl _
    | cons v vs ih =>
        intro wt hwt
        simp only [walkWeight] at hwt
        cases ha : A i v with
        | none => rw [ha] at hwt; cases hwt
        | some w1 =>
            cases hb : walkWeight A v vs with
            | none => rw [ha, hb] at hwt; cases hwt
            | some w2 =>
                rw [ha, hb] at hwt; cases hwt
                have h1 := hpot i v w1 ha
                have h2 := ih v w2 hb
                have hsum := gAdd_le_add h1 h2
                simp only [List.length_cons, gNsmul_succ, walkEnd]
                have htel := gSub_tel w1 w2 (u i) (u v) (u (walkEnd v vs))
                rw [← htel]; exact hsum
  have hclosed : ∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkEnd i steps = i → walkWeight A i steps = some wt → gLe wt (gNsmul steps.length μ) := by
    intro i steps wt hend hwt
    have h := hwalk_pot i steps wt hwt
    rw [hend, gSub_add_cancel] at h; exact h
  have htight_aux : ∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkWeight A i steps = some wt →
      gSub (gAdd wt (u (walkEnd i steps))) (u i) = gNsmul steps.length μ →
      ∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ := by
    intro i steps
    induction steps generalizing i with
    | nil => intro _ _ _ _ he; exact False.elim (List.not_mem_nil he)
    | cons v vs ih =>
        intro wt hwt heq e he
        simp only [walkWeight] at hwt
        cases ha : A i v with
        | none => rw [ha] at hwt; cases hwt
        | some w1 =>
            cases hb : walkWeight A v vs with
            | none => rw [ha, hb] at hwt; cases hwt
            | some w2 =>
                rw [ha, hb] at hwt; cases hwt
                have h1 := hpot i v w1 ha
                have h2 := hwalk_pot v vs w2 hb
                have htel := gSub_tel w1 w2 (u i) (u v) (u (walkEnd v vs))
                simp only [walkEnd, List.length_cons, gNsmul_succ] at heq
                rw [← htel] at heq
                have ⟨he1, he2⟩ := gAdd_eq_add_of_le h1 h2 heq
                simp only [walkEdges] at he
                rcases List.mem_cons.mp he with rfl | htail
                · exact ⟨w1, ha, he1⟩
                · exact ih v w2 hb he2 e htail
  have htight : ∀ (i : Fin n) (steps : List (Fin n)) (wt : G),
      walkEnd i steps = i → walkWeight A i steps = some wt → wt = gNsmul steps.length μ →
      ∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ := by
    intro i steps wt hend hwt heq
    apply htight_aux i steps wt hwt
    rw [hend, gSub_add_cancel]; exact heq
  have hconv_aux : ∀ (i : Fin n) (steps : List (Fin n)),
      (∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ) →
      walkWeight A i steps = some (gAdd (gNsmul steps.length μ) (gSub (u i) (u (walkEnd i steps)))) := by
    intro i steps
    induction steps generalizing i with
    | nil =>
        intro _; simp only [walkWeight, walkEnd, List.length_nil, gNsmul_zero, gSub_self, gZero_add]; rfl
    | cons v vs ih =>
        intro hall
        have ⟨w1, ha, he1⟩ := hall (i, v) (List.mem_cons_self ..)
        have htail := ih v (fun e he => hall e (List.mem_cons_of_mem _ he))
        simp only [walkWeight, ha, htail, walkEnd, List.length_cons, gNsmul_succ]
        change some (gAdd w1 (gAdd (gNsmul vs.length μ) (gSub (u v) (u (walkEnd v vs))))) = _
        congr 1
        have hw1 : w1 = gAdd μ (gSub (u i) (u v)) := by
          have h' := congrArg (fun z => gAdd z (gSub (u i) (u v))) he1
          unfold gSub at h' ⊢
          calc w1 = gAdd w1 (gAdd (gAdd (u v) (gNeg (u v))) (gAdd (gNeg (u i)) (u i))) := by
                    rw [gAdd_right_neg, gAdd_left_neg, gZero_add, gAdd_zero]
            _ = gAdd (gAdd (gAdd w1 (u v)) (gNeg (u i))) (gAdd (u i) (gNeg (u v))) := by ac_rfl
            _ = gAdd μ (gAdd (u i) (gNeg (u v))) := h'
        rw [hw1]
        calc gAdd (gAdd μ (gSub (u i) (u v))) (gAdd (gNsmul vs.length μ) (gSub (u v) (u (walkEnd v vs))))
            = gAdd (gAdd μ (gNsmul vs.length μ)) (gAdd (gSub (u i) (u v)) (gSub (u v) (u (walkEnd v vs)))) := by
                rw [gAdd_assoc, gAdd_left_comm (gSub (u i) (u v)) (gNsmul vs.length μ), ← gAdd_assoc]
          _ = gAdd (gAdd μ (gNsmul vs.length μ)) (gSub (u i) (u (walkEnd v vs))) := by rw [gSub_add_sub]
  have hconv : ∀ (i : Fin n) (steps : List (Fin n)),
      walkEnd i steps = i →
      (∀ e ∈ walkEdges i steps, ∃ w : G, A e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = μ) →
      walkWeight A i steps = some (gNsmul steps.length μ) := by
    intro i steps hend hall
    have h := hconv_aux i steps hall
    rw [hend, gSub_self, gAdd_zero] at h; exact h
  exact ⟨hwalk_pot, hclosed, htight, hconv⟩

/-- Finite pigeonhole principle on `Fin n`: any function `f : Nat → Fin n` repeats within `0..n`. -/
private theorem fin_pigeonhole {n : Nat} (f : Nat → Fin n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ f a = f b := by
  -- Prove for every subset-bound `m`: if `∀ k ≤ m, f k < m`, there is a repeat in `0..m`.
  have aux : ∀ (m : Nat) (g : Nat → Nat), (∀ k, k ≤ m → g k < m) →
      ∃ a b : Nat, a < b ∧ b ≤ m ∧ g a = g b := by
    intro m; induction m with
    | zero => intro g hg; exfalso; exact Nat.not_lt_zero _ (hg 0 (Nat.le_refl 0))
    | succ m ih =>
        intro g hg
        -- Check whether `g` hits value `m` at two distinct indices `≤ m+1`
        let hitsM := (List.range (m + 2)).filter (fun k => decide (g k = m))
        cases h0 : hitsM with
        | nil =>
            -- No index `≤ m+1` maps to `m`, so all `k ≤ m` satisfy `g k < m`
            have hlt : ∀ k, k ≤ m → g k < m := by
              intro k hk
              have hlt1 := hg k (by omega)
              have hne : g k ≠ m := by
                intro heq
                have hmem : k ∈ hitsM := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true heq⟩
                rw [h0] at hmem; exact List.not_mem_nil hmem
              omega
            rcases ih g hlt with ⟨a, b, hab, hbm, heq⟩
            exact ⟨a, b, hab, by omega, heq⟩
        | cons k1 rest =>
            cases rest with
            | nil =>
                -- Exactly one index `k1 ≤ m+1` maps to `m`; skip `k1` to map `0..m` into `0..m-1`!
                have hk1_mem : k1 ∈ hitsM := by rw [h0]; exact List.mem_cons_self ..
                have hk1_lt : k1 ≤ m + 1 := by
                  have := (List.mem_filter.mp hk1_mem).1; rw [List.mem_range] at this; omega
                let skip : Nat → Nat := fun j => if j < k1 then j else j + 1
                have hskip_lt : ∀ j, j ≤ m → g (skip j) < m := by
                  intro j hj
                  have hs_le : skip j ≤ m + 1 := by unfold skip; split <;> omega
                  have hlt1 := hg (skip j) hs_le
                  have hne : g (skip j) ≠ m := by
                    intro heq
                    have hmem : skip j ∈ hitsM := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true heq⟩
                    rw [h0] at hmem
                    rcases List.mem_cons.mp hmem with heq2 | hnil
                    · unfold skip at heq2; split at heq2 <;> omega
                    · exact List.not_mem_nil hnil
                  omega
                rcases ih (fun j => g (skip j)) hskip_lt with ⟨a, b, hab, hbm, heq⟩
                refine ⟨skip a, skip b, ?_, ?_, heq⟩
                · unfold skip; split <;> split <;> omega
                · unfold skip; split <;> omega
            | cons k2 _ =>
                have hm1 : k1 ∈ hitsM := by rw [h0]; exact List.mem_cons_self ..
                have hm2 : k2 ∈ hitsM := by rw [h0]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                have h1 := List.mem_filter.mp hm1
                have h2 := List.mem_filter.mp hm2
                have hg1 : g k1 = m := of_decide_eq_true h1.2
                have hg2 : g k2 = m := of_decide_eq_true h2.2
                have hle1 : k1 ≤ m + 1 := by rw [List.mem_range] at h1; omega
                have hle2 : k2 ≤ m + 1 := by rw [List.mem_range] at h2; omega
                -- Prove `k1 ≠ k2` using `List.nodup` of `List.range`
                have hnd : ∀ (l : List Nat), l.Pairwise (· ≠ ·) → (l.filter (fun k => decide (g k = m))).Pairwise (· ≠ ·) := by
                  intro l hl; induction l with
                  | nil => exact List.Pairwise.nil
                  | cons x xs ihl =>
                      cases hl with
                      | cons hx hxs =>
                          simp only [List.filter_cons]
                          split
                          · exact List.Pairwise.cons (fun y hy => hx y (List.mem_filter.mp hy).1) (ihl hxs)
                          · exact ihl hxs
                have hrange_pw : ∀ r : Nat, (List.range r).Pairwise (· ≠ ·) := by
                  intro r; induction r with
                  | zero => exact List.Pairwise.nil
                  | succ r ihr =>
                      rw [List.range_succ, List.pairwise_append]
                      refine ⟨ihr, List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil, ?_⟩
                      intro x hx y hy
                      have hxr := List.mem_range.mp hx
                      rcases List.mem_cons.mp hy with rfl | hnil
                      · omega
                      · exact False.elim (List.not_mem_nil hnil)
                have hpw := hnd (List.range (m + 2)) (hrange_pw (m + 2))
                have h0' : (List.range (m + 2)).filter (fun k => decide (g k = m)) = k1 :: k2 :: _ := h0
                rw [h0'] at hpw
                cases hpw with
                | cons hne _ =>
                    have hk12 : k1 ≠ k2 := hne k2 (List.mem_cons_self ..)
                    by_cases hlt : k1 < k2
                    · exact ⟨k1, k2, hlt, hle2, by rw [hg1, hg2]⟩
                    · exact ⟨k2, k1, by omega, hle1, by rw [hg1, hg2]⟩
  rcases aux n (fun k => (f k).val) (fun k _ => (f k).isLt) with ⟨a, b, hab, hbn, heq⟩
  exact ⟨a, b, hab, hbn, Fin.ext heq⟩

private def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

private theorem iterFn_shift {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterFn f k (f x) = iterFn f (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem iterFn_add {α : Type} (f : α → α) (a k : Nat) (x : α) :
    iterFn f k (iterFn f a x) = iterFn f (a + k) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-- Theorem 3 (Universal Collatz-Wielandt Duality, Pigeonhole Cycle Extraction & Eigenvector Attainment):
    Over ANY `LinOrdAddCommGroup G` and ANY `n ≥ 1`:
    (i) Upper bound: if `A a b = some w → w + v b - v a ≤ M`, then every closed walk of length `L`
        satisfies `wt ≤ L • M`;
    (ii) Lower bound (finite pigeonhole): if every vertex `i` has an outgoing edge `(i, next i)` with
        `A i (next i) = some w ∧ m ≤ w + v (next i) - v i`, then there EXISTS a directed closed walk
        `W` of length `1 ≤ W.length ≤ n` with finite weight `wt ≥ W.length • m`;
    (iii) Exact eigenvector attainment (resolving v1's Thm 2.1(a) omission): if `A ⊗ u = μ + u`
          (`∀ i, tMatVec A u i = some (μ + u i)`), then BOTH upper bound `≤ μ` on all edges AND
          lower-bound attainment `∃ j, A i j + u j - u i = μ` hold identically at every vertex `i`! -/
theorem thm03_collatz_wielandt_universal_duality_and_eigenvector_equality
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (A : TMat G n) :
    (∀ (v : TVec G n) (M : G),
      (∀ a b w, A a b = some w → gLe (gSub (gAdd w (v b)) (v a)) M) →
      ∀ i steps wt, walkEnd i steps = i → walkWeight A i steps = some wt → gLe wt (gNsmul steps.length M)) ∧
    (∀ (v : TVec G n) (m : G) (nxt : Fin n → Fin n),
      (∀ i : Fin n, ∃ w : G, A i (nxt i) = some w ∧ gLe m (gSub (gAdd w (v (nxt i))) (v i))) →
      ∃ (c : Fin n) (steps : List (Fin n)) (wt : G),
        1 ≤ steps.length ∧ steps.length ≤ n ∧ walkEnd c steps = c ∧
        walkWeight A c steps = some wt ∧ gLe (gNsmul steps.length m) wt) ∧
    (∀ (u : TVec G n) (μ : G),
      (∀ i : Fin n, tMatVec A u i = some (gAdd μ (u i))) →
      (∀ i j w, A i j = some w → gLe (gSub (gAdd w (u j)) (u i)) μ) ∧
      (∀ i : Fin n, ∃ j : Fin n, ∃ w : G, A i j = some w ∧ gSub (gAdd w (u j)) (u i) = μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v M hpot
    exact (thm02_walk_telescoping_and_critical_edge_potential A v M hpot).2.1
  · intro v m nxt hstep
    let iter : Nat → Fin n := fun k => iterFn nxt k ⟨0, hn⟩
    rcases fin_pigeonhole iter with ⟨a, b, hab, hbn, heq⟩
    have hbuild : ∀ (len : Nat) (s : Fin n),
        ∃ (steps : List (Fin n)) (wt : G),
          steps.length = len ∧
          walkEnd s steps = iterFn nxt len s ∧
          walkWeight A s steps = some wt ∧
          gLe (gNsmul len m) (gSub (gAdd wt (v (walkEnd s steps))) (v s)) := by
      intro len; induction len with
      | zero =>
          intro s
          refine ⟨[], gZero, rfl, rfl, rfl, ?_⟩
          simp only [walkEnd, gNsmul_zero, gZero_add, gSub_self]; exact gLe_refl _
      | succ len ih =>
          intro s
          rcases hstep s with ⟨w1, ha, hm1⟩
          rcases ih (nxt s) with ⟨vs, w2, hlen, hend, hwt, hm2⟩
          refine ⟨nxt s :: vs, gAdd w1 w2, by simp [hlen], ?_, ?_, ?_⟩
          · simp only [walkEnd, hend]; exact iterFn_shift nxt len s
          · simp only [walkWeight, ha, hwt]; rfl
          · simp only [walkEnd, gNsmul_succ]
            have hsum := gAdd_le_add hm1 hm2
            have htel := gSub_tel w1 w2 (v s) (v (nxt s)) (v (walkEnd (nxt s) vs))
            rw [htel] at hsum; exact hsum
    rcases hbuild (b - a) (iter a) with ⟨steps, wt, hlen, hend, hwt, hbound⟩
    have hba : a + (b - a) = b := by omega
    have hclosed : walkEnd (iter a) steps = iter a := by
      rw [hend]; change iterFn nxt (b - a) (iterFn nxt a ⟨0, hn⟩) = iter a
      rw [iterFn_add, hba]; exact heq.symm
    rw [hclosed, gSub_add_cancel] at hbound
    exact ⟨iter a, steps, wt, by omega, by omega, hclosed, hwt, by rw [hlen]; exact hbound⟩
  · intro u μ heig
    constructor
    · intro i j w ha
      have hle : tLe (tMul (A i j) (some (u j)))
                     (tSum ((finList n).map fun k => tMul (A i k) (some (u k)))) :=
        tLe_tSum (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)
      have hi := heig i
      unfold tMatVec at hi
      rw [hi, ha] at hle
      change gLe (gAdd w (u j)) (gAdd μ (u i)) at hle
      have h1 := gAdd_le_add_right hle (gNeg (u i))
      change gLe (gSub (gAdd w (u j)) (u i)) (gSub (gAdd μ (u i)) (u i)) at h1
      rw [gSub_add_cancel] at h1
      exact h1
    · intro i
      have hi := heig i
      unfold tMatVec at hi
      have hmem := tSum_eq_some_exists hi
      rcases List.mem_map.mp hmem with ⟨j, _, hmul⟩
      cases ha : A i j with
      | none => rw [ha] at hmul; cases hmul
      | some w =>
          rw [ha] at hmul
          have hhm : gAdd w (u j) = gAdd μ (u i) := Option.some.inj hmul
          refine ⟨j, w, ha, ?_⟩
          rw [hhm, gSub_add_cancel]

/-- Auxiliary walk vertex list (length = `steps.length + 1`) for cycle removal. -/
private def walkVerts {n : Nat} (s : Fin n) : List (Fin n) → List (Fin n)
  | [] => [s]
  | v :: vs => s :: walkVerts v vs

private theorem walkVerts_length {n : Nat} (s : Fin n) (steps : List (Fin n)) :
    (walkVerts s steps).length = steps.length + 1 := by
  induction steps generalizing s with
  | nil => rfl
  | cons v vs ih => simp [walkVerts, ih]

/-- Extract prefix of length `k` and suffix from a walk. -/
private theorem walk_split_at {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (s : Fin n) (steps : List (Fin n)) (k : Nat) (hk : k ≤ steps.length) :
    ∃ (p q : List (Fin n)),
      steps = p ++ q ∧ p.length = k ∧
      walkEnd s steps = walkEnd (walkEnd s p) q ∧
      walkWeight A s steps = tMul (walkWeight A s p) (walkWeight A (walkEnd s p) q) := by
  refine ⟨steps.take k, steps.drop k, (List.take_append_drop k steps).symm,
          by rw [List.length_take]; omega, ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop k steps]
    exact walkEnd_append s (steps.take k) (steps.drop k)
  · conv => lhs; rw [← List.take_append_drop k steps]
    exact walkWeight_append A s (steps.take k) (steps.drop k)

private theorem walkVerts_get {n : Nat} (s : Fin n) (steps : List (Fin n)) (k : Nat) (hk : k ≤ steps.length) :
    (walkVerts s steps).get ⟨k, by rw [walkVerts_length]; omega⟩ = walkEnd s (steps.take k) := by
  induction steps generalizing s k with
  | nil =>
      simp at hk; subst hk; rfl
  | cons v vs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [walkVerts, List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons, walkEnd]
          exact ih v k (by simp at hk; omega)

/-- Cycle-removal walk shortening: if `Abar` has no positive closed walk, every walk can be shortened
    to length `< n` without decreasing its weight! -/
theorem walk_shorten_no_pos_cycle {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n)
    (Abar : TMat G n)
    (hnpc : ∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero) :
    ∀ (steps : List (Fin n)) (i : Fin n),
      ∃ steps' : List (Fin n),
        steps'.length < n ∧ walkEnd i steps' = walkEnd i steps ∧
        tLe (walkWeight Abar i steps) (walkWeight Abar i steps') := by
  -- Strong induction on `steps.length`
  intro steps
  suffices hstrong : ∀ (L : Nat) (st : List (Fin n)) (i : Fin n), st.length ≤ L →
      ∃ st' : List (Fin n), st'.length < n ∧ walkEnd i st' = walkEnd i st ∧
        tLe (walkWeight Abar i st) (walkWeight Abar i st') from
    fun i => hstrong steps.length steps i (Nat.le_refl _)
  intro L; induction L with
  | zero =>
      intro st i hle
      have h0 : st.length = 0 := by omega
      exact ⟨st, by omega, rfl, tLe_refl _⟩
  | succ L ih =>
      intro st i hle
      by_cases hlt : st.length < n
      · exact ⟨st, hlt, rfl, tLe_refl _⟩
      · -- `st.length ≥ n`, so `walkVerts i st` has `≥ n + 1` vertices in `Fin n`!
        let f : Nat → Fin n := fun k =>
          if hk : k ≤ st.length then (walkVerts i st).get ⟨k, by rw [walkVerts_length]; omega⟩
          else ⟨0, hn⟩
        rcases fin_pigeonhole f with ⟨a, b, hab, hbn, heq⟩
        have ha_le : a ≤ st.length := by omega
        have hb_le : b ≤ st.length := by omega
        have hfa : f a = walkEnd i (st.take a) := by
          unfold f; simp only [ha_le, dite_true]; exact walkVerts_get i st a ha_le
        have hfb : f b = walkEnd i (st.take b) := by
          unfold f; simp only [hb_le, dite_true]; exact walkVerts_get i st b hb_le
        have hmid_eq : walkEnd i (st.take a) = walkEnd i (st.take b) := by rw [← hfa, ← hfb, heq]
        -- Split `st = p ++ cyc ++ q` where `p = st.take a`, `cyc = (st.take b).drop a`, `q = st.drop b`
        let p := st.take a
        let cyc := (st.take b).drop a
        let q := st.drop b
        have hp_len : p.length = a := by unfold p; rw [List.length_take]; omega
        have hpc : p ++ cyc = st.take b := by
          unfold p cyc
          have hta : (st.take b).take a = st.take a := by rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← hta, List.take_append_drop]
        have hst_eq : st = (p ++ cyc) ++ q := by rw [hpc]; exact (List.take_append_drop b st).symm
        have hcyc_len : cyc.length = b - a := by
          unfold cyc; rw [List.length_drop, List.length_take]; omega
        have hcyc_closed : walkEnd (walkEnd i p) cyc = walkEnd i p := by
          rw [← walkEnd_append, hpc]; exact hmid_eq.symm
        let st_short := p ++ q
        have hshort_len : st_short.length < st.length := by
          unfold st_short; rw [List.length_append]
          have hq_len : q.length = st.length - b := by unfold q; rw [List.length_drop]
          omega
        have hshort_end : walkEnd i st_short = walkEnd i st := by
          unfold st_short
          rw [walkEnd_append]
          conv => rhs; rw [hst_eq]
          rw [walkEnd_append, walkEnd_append, hcyc_closed]
        have hshort_wt : tLe (walkWeight Abar i st) (walkWeight Abar i st_short) := by
          unfold st_short
          conv => lhs; rw [hst_eq]
          rw [walkWeight_append, walkWeight_append, walkWeight_append, walkEnd_append, hcyc_closed]
          cases hwc : walkWeight Abar (walkEnd i p) cyc with
          | none => cases walkWeight Abar i p <;> trivial
          | some wc =>
              have hle0 : gLe wc gZero := hnpc (walkEnd i p) cyc wc hcyc_closed hwc
              have h1 : tLe (tMul (walkWeight Abar i p) (some wc)) (tMul (walkWeight Abar i p) tOne) :=
                tMul_le_mul (tLe_refl _) hle0
              rw [tMul_one] at h1
              exact tMul_le_mul h1 (tLe_refl _)
        rcases ih st_short i (by omega) with ⟨st', hlt', hend', hwt'⟩
        exact ⟨st', hlt', by rw [hend', hshort_end], tLe_trans hshort_wt hwt'⟩

/-- Theorem 4 (Universal Kleene-Star Stabilization, Idempotence & Critical Eigenvector Theorem):
    Resolves v1's Thm 2.1(a) `Abar ⊗ Abar* = Abar+` omission completely via cycle-removal shortening:
    Whenever `Abar` has no positive closed walk (`n ≥ 1`):
    (i) `∀ k : Nat, tMatLe (tMatPow Abar k) (kleeneStar Abar)` (finite `n-1` truncation absorbs ALL powers!);
    (ii) Exact diagonal `kleeneStar Abar i i = some 0` for all `i`;
    (iii) Submultiplicativity `tMul (kleeneStar Abar i j) (kleeneStar Abar j k) ≤ kleeneStar Abar i k`
          and exact idempotence `tMatMul (kleeneStar Abar) (kleeneStar Abar) i j = kleeneStar Abar i j`;
    (iv) Exact `tMatMul Abar (kleeneStar Abar) i j = kleenePlus Abar i j`;
    (v) Critical Eigenvector Theorem: if `c` is a critical vertex (`kleenePlus Abar c c = some 0`)
        and column `c` of `kleeneStar Abar` is finite (`∀ i, kleeneStar Abar i c = some (u i)`),
        then `∀ i, tMatVec Abar u i = some (u i)` (exact tropical eigenvector `Abar ⊗ u = u`)! -/
theorem thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (Abar : TMat G n)
    (hnpc : ∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero) :
    (∀ k : Nat, tMatLe (tMatPow Abar k) (kleeneStar Abar)) ∧
    (∀ i : Fin n, kleeneStar Abar i i = tOne) ∧
    (∀ i j k : Fin n, tLe (tMul (kleeneStar Abar i j) (kleeneStar Abar j k)) (kleeneStar Abar i k)) ∧
    (∀ i j : Fin n, tMatMul (kleeneStar Abar) (kleeneStar Abar) i j = kleeneStar Abar i j) ∧
    (∀ i j : Fin n, tMatMul Abar (kleeneStar Abar) i j = kleenePlus Abar i j) ∧
    (∀ (c : Fin n) (u : TVec G n),
      kleenePlus Abar c c = tOne →
      (∀ i : Fin n, kleeneStar Abar i c = some (u i)) →
      ∀ i : Fin n, tMatVec Abar u i = some (u i)) := by
  have hpow_le_star : ∀ k : Nat, tMatLe (tMatPow Abar k) (kleeneStar Abar) := by
    intro k i j
    cases h : tMatPow Abar k i j with
    | none => exact tBot_le _
    | some w =>
        rcases tMatPow_eq_some_exists_walk Abar k i j w h with ⟨steps, _, hend, hwt⟩
        rcases walk_shorten_no_pos_cycle hn Abar hnpc steps i with ⟨st', hlt', hend', hle'⟩
        have hstep1 : tLe (some w) (walkWeight Abar i st') := by rw [← hwt]; exact hle'
        have hstep2 : tLe (walkWeight Abar i st') (tMatPow Abar st'.length i j) := by
          rw [← hend, ← hend']; exact walkWeight_le_tMatPow Abar i st'
        have hstep3 : tLe (tMatPow Abar st'.length i j) (kleeneStar Abar i j) :=
          tLe_tSum (List.mem_map.mpr ⟨st'.length, List.mem_range.mpr hlt', rfl⟩)
        exact tLe_trans hstep1 (tLe_trans hstep2 hstep3)
  have hdiag : ∀ i : Fin n, kleeneStar Abar i i = tOne := by
    intro i
    apply tLe_antisymm
    · apply tSum_le; intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      cases h : tMatPow Abar k i i with
      | none => exact tBot_le _
      | some w =>
          rcases tMatPow_eq_some_exists_walk Abar k i i w h with ⟨steps, _, hend, hwt⟩
          exact hnpc i steps w hend hwt
    · have h0 : tMatPow Abar 0 i i = tOne := by simp [tMatPow, tMatId]
      rw [← h0]; exact hpow_le_star 0 i i
  have hsub : ∀ i j k : Fin n,
      tLe (tMul (kleeneStar Abar i j) (kleeneStar Abar j k)) (kleeneStar Abar i k) := by
    intro i j k
    unfold kleeneStar
    rw [tSum_map_mul_right]
    apply tSum_le; intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rw [tSum_map_mul_left]
    apply tSum_le; intro y hy
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    have h1 : tLe (tMul (tMatPow Abar a i j) (tMatPow Abar b j k))
                  (tMatMul (tMatPow Abar a) (tMatPow Abar b) i k) :=
      tLe_tSum (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)
    rw [← tMatPow_add] at h1
    exact tLe_trans h1 (hpow_le_star (a + b) i k)
  have hidem : ∀ i j : Fin n, tMatMul (kleeneStar Abar) (kleeneStar Abar) i j = kleeneStar Abar i j := by
    intro i j
    apply tLe_antisymm
    · apply tSum_le; intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact hsub i k j
    · have h1 : tLe (tMul (kleeneStar Abar i i) (kleeneStar Abar i j))
                    (tMatMul (kleeneStar Abar) (kleeneStar Abar) i j) :=
        tLe_tSum (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩)
      rw [hdiag i, tOne_mul] at h1; exact h1
  have hplus : ∀ i j : Fin n, tMatMul Abar (kleeneStar Abar) i j = kleenePlus Abar i j := by
    intro i j
    unfold tMatMul kleeneStar kleenePlus
    calc tSum ((finList n).map fun k => tMul (Abar i k) (tSum ((List.range n).map fun m => tMatPow Abar m k j)))
        = tSum ((finList n).map fun k => tSum ((List.range n).map fun m => tMul (Abar i k) (tMatPow Abar m k j))) := by
            congr 1; apply List.map_congr_left; intro k _; exact tSum_map_mul_left _ _ _
      _ = tSum ((List.range n).map fun m => tSum ((finList n).map fun k => tMul (Abar i k) (tMatPow Abar m k j))) :=
            tSum_swap _ _ _
      _ = tSum ((List.range n).map fun m => tMatPow Abar (m + 1) i j) := rfl
  have heig : ∀ (c : Fin n) (u : TVec G n),
      kleenePlus Abar c c = tOne →
      (∀ i : Fin n, kleeneStar Abar i c = some (u i)) →
      ∀ i : Fin n, tMatVec Abar u i = some (u i) := by
    intro c u hcc hfin i
    have hvec_eq : tMatVec Abar u i = tMatMul Abar (kleeneStar Abar) i c := by
      unfold tMatVec tMatMul
      congr 1; apply List.map_congr_left; intro j _; rw [hfin j]
    rw [hvec_eq, hplus i c, ← hfin i]
    apply tLe_antisymm
    · apply tSum_le; intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact hpow_le_star (k + 1) i c
    · -- Every term `k < n` of `kleeneStar Abar i c` is `≤ kleenePlus Abar i c`!
      apply tSum_le; intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      have hkn : k < n := List.mem_range.mp hk
      cases k with
      | zero =>
          simp only [tMatPow, tMatId]
          split
          · next h => subst h; rw [hcc]; exact tLe_refl _
          · exact tBot_le _
      | succ k' =>
          exact tLe_tSum (List.mem_map.mpr ⟨k', List.mem_range.mpr (by omega), rfl⟩)
  exact ⟨hpow_le_star, hdiag, hsub, hidem, hplus, heig⟩

/-- An edge `(a, b)` is critical in `Abar` if it lies on some zero-weight closed walk of `Abar`. -/
def isCritEdge {G : Type} [LinOrdAddCommGroup G] {n : Nat} (Abar : TMat G n) (a b : Fin n) : Prop :=
  ∃ (c : Fin n) (steps : List (Fin n)),
    walkEnd c steps = c ∧ walkWeight Abar c steps = tOne ∧ (a, b) ∈ walkEdges c steps

/-- Theorem 5 (Symmetrized Kleene-Star Quotient Pseudometric & Exact Critical-SCC Zero-Distance Law):
    For any no-positive-cycle `Abar` (`n ≥ 1`) with finite Kleene star `kleeneStar Abar i j = some (K i j)`
    and finite potential `u` (`Abar a b = some w → w + u b - u a ≤ 0`), define `dA i j := -(K i j + K j i)`:
    (i) `dA` is a symmetric nonnegative pseudometric (`dA i i = 0`, `dA i j = dA j i`, `0 ≤ dA i j`,
        `dA i k ≤ dA i j + dA j k`);
    (ii) Exact Zero-Distance Characterization (with full converse via potential telescoping from `thm02`!):
        For all distinct `i ≠ j`, `dA i j = 0 ↔` there exist non-empty walks `P` (`i → j`) and `Q` (`j → i`)
        all of whose edges belong to `E^c` (i.e., `i` and `j` lie in the same SCC of `G^c(A)`). -/
theorem thm05_kleene_quotient_pseudometric_and_critical_scc_characterization
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (Abar : TMat G n)
    (hnpc : ∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero)
    (K : Fin n → Fin n → G) (hK : ∀ i j, kleeneStar Abar i j = some (K i j))
    (u : TVec G n) (hpot : ∀ a b w, Abar a b = some w → gLe (gSub (gAdd w (u b)) (u a)) gZero) :
    let dA : Fin n → Fin n → G := fun i j => gNeg (gAdd (K i j) (K j i))
    (∀ i, dA i i = gZero) ∧
    (∀ i j, dA i j = dA j i) ∧
    (∀ i j, gLe gZero (dA i j)) ∧
    (∀ i j k, gLe (dA i k) (gAdd (dA i j) (dA j k))) ∧
    (∀ i j : Fin n, i ≠ j →
      (dA i j = gZero ↔
        ∃ (P Q : List (Fin n)),
          1 ≤ P.length ∧ 1 ≤ Q.length ∧
          walkEnd i P = j ∧ walkEnd j Q = i ∧
          (∀ e ∈ walkEdges i P, isCritEdge Abar e.1 e.2) ∧
          (∀ e ∈ walkEdges j Q, isCritEdge Abar e.1 e.2))) := by
  have h4 := thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector hn Abar hnpc
  have hdiagK : ∀ i, K i i = gZero := fun i => by
    have h1 := h4.2.1 i; rw [hK i i] at h1; exact Option.some.inj h1
  have hsubK : ∀ i j k, gLe (gAdd (K i j) (K j k)) (K i k) := fun i j k => by
    have h1 := h4.2.2.1 i j k; rw [hK i j, hK j k, hK i k] at h1; exact h1
  have hsum_nonpos : ∀ i j, gLe (gAdd (K i j) (K j i)) gZero := fun i j => by
    have h1 := hsubK i j i; rw [hdiagK i] at h1; exact h1
  have hstar_walk : ∀ i j : Fin n, ∃ st : List (Fin n),
      st.length < n ∧ walkEnd i st = j ∧ walkWeight Abar i st = some (K i j) := by
    intro i j
    have h1 := hK i j; unfold kleeneStar at h1
    have hmem := tSum_eq_some_exists h1
    rcases List.mem_map.mp hmem with ⟨k, hk, hpow⟩
    rcases tMatPow_eq_some_exists_walk Abar k i j (K i j) hpow with ⟨st, hlen, hend, hwt⟩
    exact ⟨st, by rw [hlen]; exact List.mem_range.mp hk, hend, hwt⟩
  have hwalk_le_K : ∀ i st wt, walkWeight Abar i st = some wt → gLe wt (K i (walkEnd i st)) := by
    intro i st wt hwt
    have h1 := walkWeight_le_tMatPow Abar i st
    have h2 := h4.1 st.length i (walkEnd i st)
    have h3 := tLe_trans h1 h2
    rw [hwt, hK i (walkEnd i st)] at h3; exact h3
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hdiagK i, gZero_add, gNeg_zero]
  · intro i j; rw [gAdd_comm (K i j) (K j i)]
  · intro i j
    have h1 := gNeg_le_neg (hsum_nonpos i j); rw [gNeg_zero] at h1; exact h1
  · intro i j k
    have h1 := gAdd_le_add (hsubK i j k) (hsubK k j i)
    have h2 := gNeg_le_neg h1
    rw [gNeg_add (gAdd (K i j) (K j k)) (gAdd (K k j) (K j i))] at h2
    have hrearr : gAdd (gNeg (gAdd (K i j) (K j k))) (gNeg (gAdd (K k j) (K j i))) =
                  gAdd (gNeg (gAdd (K i j) (K j i))) (gNeg (gAdd (K j k) (K k j))) := by
      simp only [gNeg_add]; ac_rfl
    rw [hrearr] at h2; exact h2
  · intro i j hne
    constructor
    · intro hd0
      have hsum0 : gAdd (K i j) (K j i) = gZero := by
        have h := congrArg gNeg hd0; rw [gNeg_neg, gNeg_zero] at h; exact h
      rcases hstar_walk i j with ⟨P, _, hPend, hPwt⟩
      rcases hstar_walk j i with ⟨Q, _, hQend, hQwt⟩
      have hPne : 1 ≤ P.length := by
        cases P with
        | nil => simp [walkEnd] at hPend; exact False.elim (hne hPend)
        | cons _ _ => simp
      have hQne : 1 ≤ Q.length := by
        cases Q with
        | nil => simp [walkEnd] at hQend; exact False.elim (hne hQend.symm)
        | cons _ _ => simp
      have hPQend : walkEnd i (P ++ Q) = i := by rw [walkEnd_append, hPend, hQend]
      have hPQwt : walkWeight Abar i (P ++ Q) = tOne := by
        rw [walkWeight_append, hPend, hPwt, hQwt]; show some (gAdd (K i j) (K j i)) = some gZero
        rw [hsum0]
      refine ⟨P, Q, hPne, hQne, hPend, hQend, ?_, ?_⟩
      · intro e he
        exact ⟨i, P ++ Q, hPQend, hPQwt, by rw [walkEdges_append]; exact List.mem_append_left _ he⟩
      · intro e he
        exact ⟨i, P ++ Q, hPQend, hPQwt, by rw [walkEdges_append, hPend]; exact List.mem_append_right _ he⟩
    · rintro ⟨P, Q, _, _, hPend, hQend, hPcrit, hQcrit⟩
      -- Every critical edge is tight w.r.t. `u` by `thm02`, so `P ++ Q` has exact weight 0!
      have h2 := thm02_walk_telescoping_and_critical_edge_potential Abar u gZero hpot
      have hcrit_tight : ∀ a b, isCritEdge Abar a b →
          ∃ w : G, Abar a b = some w ∧ gSub (gAdd w (u b)) (u a) = gZero := by
        intro a b ⟨c, st, hst_end, hst_wt, hmem⟩
        exact h2.2.2.1 c st gZero hst_end hst_wt (gNsmul_zero_val st.length).symm (a, b) hmem
      have hPQend : walkEnd i (P ++ Q) = i := by rw [walkEnd_append, hPend, hQend]
      have hPQedges : ∀ e ∈ walkEdges i (P ++ Q),
          ∃ w : G, Abar e.1 e.2 = some w ∧ gSub (gAdd w (u e.2)) (u e.1) = gZero := by
        intro e he
        rw [walkEdges_append, hPend] at he
        rcases List.mem_append.mp he with h1 | h2e
        · exact hcrit_tight e.1 e.2 (hPcrit e h1)
        · exact hcrit_tight e.1 e.2 (hQcrit e h2e)
      have hPQwt : walkWeight Abar i (P ++ Q) = tOne := by
        have h := h2.2.2.2 i (P ++ Q) hPQend hPQedges
        rw [gNsmul_zero_val] at h; exact h
      rw [walkWeight_append, hPend] at hPQwt
      cases hPw : walkWeight Abar i P with
      | none => rw [hPw] at hPQwt; simp [tMul, tOne] at hPQwt
      | some wp =>
          cases hQw : walkWeight Abar j Q with
          | none => rw [hPw, hQw] at hPQwt; simp [tMul, tOne] at hPQwt
          | some wq =>
              rw [hPw, hQw] at hPQwt
              have hsum_pq : gAdd wp wq = gZero := Option.some.inj hPQwt
              have hleP : gLe wp (K i j) := by rw [← hPend]; exact hwalk_le_K i P wp hPw
              have hleQ : gLe wq (K j i) := by rw [← hQend]; exact hwalk_le_K j Q wq hQw
              have hsum_ge : gLe gZero (gAdd (K i j) (K j i)) := by
                have h := gAdd_le_add hleP hleQ
                rw [hsum_pq] at h; exact h
              have hsum0 : gAdd (K i j) (K j i) = gZero := gLe_antisymm (hsum_nonpos i j) hsum_ge
              rw [hsum0, gNeg_zero]

/-! ### Finite-Entry Hilbert Projective Seminorm, Oscillation Ceiling & Non-Expansiveness (Thm 6) -/

/-- Hilbert projective seminorm `‖x‖_H = max_i x_i - min_i x_i` on `TVec G n` (`n ≥ 1`). -/
def hilbertNorm {G : Type} [LinOrdAddCommGroup G] {n : Nat} (x : TVec G n) : G :=
  gSub (gListMax gZero ((finList n).map x)) (gListMin gZero ((finList n).map x))

/-- Tropical matrix-vector product `(A ⊗ x)_i = max_k (A i k + x k)` for finite-entry `A`. -/
def tMatVecFin {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : Fin n → Fin n → G) (x : TVec G n) : TVec G n :=
  fun i => gListMax gZero ((finList n).map fun k => gAdd (A i k) (x k))

/-- Theorem 6 (Universal Hilbert Oscillation Ceiling, Non-Expansiveness, and Sharp Attainment Witness):
    Over ANY `LinOrdAddCommGroup G` and ANY finite-entry matrix `A : Fin n → Fin n → G` (`n ≥ 1`):
    (i) Oscillation ceiling: if `∀ i j k, A i k - A j k ≤ Δ`, then `‖A ⊗ x‖_H ≤ Δ` for ALL `x : Fin n → G`;
    (ii) Hilbert non-expansiveness: `‖A ⊗ x - A ⊗ y‖_H ≤ ‖x - y‖_H` for ALL `x, y : Fin n → G`;
    (iii) Sharpness witness (addressing v1's tightness critique): if `(i*, j*, k*)` attains `A i* k* - A j* k* = Δ`
          and `M` dominates every column gap `A a b - A a k* ≤ M`, then the peaked vector `x(k*) = M`,
          `x(k ≠ k*) = 0` achieves exact equality `‖A ⊗ x‖_H = Δ`! -/
theorem thm06_hilbert_oscillation_ceiling_and_nonexpansiveness
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (A : Fin n → Fin n → G) :
    (∀ (Δ : G) (x : TVec G n),
      (∀ i j k : Fin n, gLe (gSub (A i k) (A j k)) Δ) →
      gLe (hilbertNorm (tMatVecFin A x)) Δ) ∧
    (∀ x y : TVec G n,
      gLe (hilbertNorm (fun i => gSub (tMatVecFin A x i) (tMatVecFin A y i)))
          (hilbertNorm (fun i => gSub (x i) (y i)))) ∧
    (∀ (Δ M : G) (i0 j0 k0 : Fin n),
      (∀ i j k : Fin n, gLe (gSub (A i k) (A j k)) Δ) →
      gSub (A i0 k0) (A j0 k0) = Δ →
      (∀ a b : Fin n, gLe (gSub (A a b) (A a k0)) M) →
      hilbertNorm (tMatVecFin A (fun k => if k = k0 then M else gZero)) = Δ) := by
  have hne : (finList n) ≠ [] := finList_ne_nil hn
  have hne_map : ∀ f : Fin n → G, ((finList n).map f) ≠ [] := fun f h =>
    hne (List.map_eq_nil_iff.mp h)
  have hpair_ceiling : ∀ (Δ : G) (x : TVec G n),
      (∀ i j k : Fin n, gLe (gSub (A i k) (A j k)) Δ) →
      gLe (hilbertNorm (tMatVecFin A x)) Δ := by
    intro Δ x hΔ
    unfold hilbertNorm
    have hmax_mem := gListMax_mem (d := gZero) (hne_map (tMatVecFin A x))
    have hmin_mem := gListMin_mem (d := gZero) (hne_map (tMatVecFin A x))
    rcases List.mem_map.mp hmax_mem with ⟨i, _, hi⟩
    rcases List.mem_map.mp hmin_mem with ⟨j, _, hj⟩
    rw [← hi, ← hj]
    have hki_mem := gListMax_mem (d := gZero) (hne_map (fun k => gAdd (A i k) (x k)))
    rcases List.mem_map.mp hki_mem with ⟨k, _, hk⟩
    have hkj : gLe (gAdd (A j k) (x k)) (tMatVecFin A x j) :=
      gLe_listMax (List.mem_map.mpr ⟨k, mem_finList k, rfl⟩)
    change gLe (gSub (gListMax gZero ((finList n).map fun k => gAdd (A i k) (x k))) (tMatVecFin A x j)) Δ
    rw [← hk]
    have hsub1 := gSub_le_sub (gLe_refl (gAdd (A i k) (x k))) hkj
    have hcancel : gSub (gAdd (A i k) (x k)) (gAdd (A j k) (x k)) = gSub (A i k) (A j k) := by
      unfold gSub; rw [gNeg_add, gAdd_assoc, gAdd_left_comm (x k) (gNeg (A j k)),
                        gAdd_right_neg, gAdd_zero]
    rw [hcancel] at hsub1
    exact gLe_trans hsub1 (hΔ i j k)
  refine ⟨hpair_ceiling, ?_, ?_⟩
  · intro x y
    unfold hilbertNorm
    let Mx := gListMax gZero ((finList n).map fun k => gSub (x k) (y k))
    let Mn := gListMin gZero ((finList n).map fun k => gSub (x k) (y k))
    have hup : ∀ i : Fin n, gLe (gSub (tMatVecFin A x i) (tMatVecFin A y i)) Mx := by
      intro i
      have hki_mem := gListMax_mem (d := gZero) (hne_map (fun k => gAdd (A i k) (x k)))
      rcases List.mem_map.mp hki_mem with ⟨k, _, hk⟩
      have hky : gLe (gAdd (A i k) (y k)) (tMatVecFin A y i) :=
        gLe_listMax (List.mem_map.mpr ⟨k, mem_finList k, rfl⟩)
      change gLe (gSub (gListMax gZero ((finList n).map fun k => gAdd (A i k) (x k))) (tMatVecFin A y i)) Mx
      rw [← hk]
      have hsub1 := gSub_le_sub (gLe_refl (gAdd (A i k) (x k))) hky
      have hcancel : gSub (gAdd (A i k) (x k)) (gAdd (A i k) (y k)) = gSub (x k) (y k) := by
        unfold gSub; rw [gNeg_add, gAdd_assoc, gAdd_left_comm (x k) (gNeg (A i k)),
                          ← gAdd_assoc (A i k) (gNeg (A i k)), gAdd_right_neg, gZero_add]
      rw [hcancel] at hsub1
      exact gLe_trans hsub1 (gLe_listMax (List.mem_map.mpr ⟨k, mem_finList k, rfl⟩))
    have hlo : ∀ j : Fin n, gLe Mn (gSub (tMatVecFin A x j) (tMatVecFin A y j)) := by
      intro j
      have hkj_mem := gListMax_mem (d := gZero) (hne_map (fun k => gAdd (A j k) (y k)))
      rcases List.mem_map.mp hkj_mem with ⟨k, _, hk⟩
      have hkx : gLe (gAdd (A j k) (x k)) (tMatVecFin A x j) :=
        gLe_listMax (List.mem_map.mpr ⟨k, mem_finList k, rfl⟩)
      change gLe Mn (gSub (tMatVecFin A x j) (gListMax gZero ((finList n).map fun k => gAdd (A j k) (y k))))
      rw [← hk]
      have hsub1 := gSub_le_sub hkx (gLe_refl (gAdd (A j k) (y k)))
      have hcancel : gSub (gAdd (A j k) (x k)) (gAdd (A j k) (y k)) = gSub (x k) (y k) := by
        unfold gSub; rw [gNeg_add, gAdd_assoc, gAdd_left_comm (x k) (gNeg (A j k)),
                          ← gAdd_assoc (A j k) (gNeg (A j k)), gAdd_right_neg, gZero_add]
      rw [hcancel] at hsub1
      exact gLe_trans (gListMin_le (List.mem_map.mpr ⟨k, mem_finList k, rfl⟩)) hsub1
    have hmax_le : gLe (gListMax gZero ((finList n).map fun i => gSub (tMatVecFin A x i) (tMatVecFin A y i))) Mx :=
      gListMax_le (hne_map _) (fun z hz => by rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hup i)
    have hmin_ge : gLe Mn (gListMin gZero ((finList n).map fun i => gSub (tMatVecFin A x i) (tMatVecFin A y i))) :=
      gLe_listMin (hne_map _) (fun z hz => by rcases List.mem_map.mp hz with ⟨j, _, rfl⟩; exact hlo j)
    exact gSub_le_sub hmax_le hmin_ge
  · intro Δ M i0 j0 k0 hΔ heq hM
    let x : TVec G n := fun k => if k = k0 then M else gZero
    have hcol : ∀ a : Fin n, tMatVecFin A x a = gAdd (A a k0) M := by
      intro a
      apply gLe_antisymm
      · apply gListMax_le (hne_map _)
        intro z hz
        rcases List.mem_map.mp hz with ⟨b, _, rfl⟩
        unfold x; split
        · next h => subst h; exact gLe_refl _
        · rw [gAdd_zero]
          have h1 := gAdd_le_add_left (hM a b) (A a k0)
          rw [gAdd_comm (A a k0) (gSub (A a b) (A a k0)), gAdd_sub_cancel] at h1
          exact h1
      · have hmem : gAdd (A a k0) (x k0) ∈ (finList n).map fun k => gAdd (A a k) (x k) :=
          List.mem_map.mpr ⟨k0, mem_finList k0, rfl⟩
        have h1 := gLe_listMax (d := gZero) hmem
        unfold x at h1; simp only [ite_true] at h1; exact h1
    apply gLe_antisymm
    · exact hpair_ceiling Δ x hΔ
    · unfold hilbertNorm
      have h1 : gLe (tMatVecFin A x i0) (gListMax gZero ((finList n).map (tMatVecFin A x))) :=
        gLe_listMax (List.mem_map.mpr ⟨i0, mem_finList i0, rfl⟩)
      have h2 : gLe (gListMin gZero ((finList n).map (tMatVecFin A x))) (tMatVecFin A x j0) :=
        gListMin_le (List.mem_map.mpr ⟨j0, mem_finList j0, rfl⟩)
      have hsub := gSub_le_sub h1 h2
      rw [hcol i0, hcol j0] at hsub
      have hcancel : gSub (gAdd (A i0 k0) M) (gAdd (A j0 k0) M) = gSub (A i0 k0) (A j0 k0) := by
        unfold gSub; rw [gNeg_add, gAdd_assoc, gAdd_left_comm M (gNeg (A j0 k0)),
                          gAdd_right_neg, gAdd_zero]
      rw [hcancel, heq] at hsub; exact hsub

/-! ============================================================================
    PILLAR 2: NON-ASYMPTOTIC MASLOV DEQUANTIZATION SANDWICHES, HADAMARD-POWER
    COLLATZ-WIELANDT BRACKETS, TIGHT-SUBGRAPH TRACE IDENTITY & NEWTON SPECTRA
    (Theorems 7-11)
============================================================================ -/

section QMatAlgebra

theorem q_le_refl (x : QField) : x ≤ x := gLe_refl (G := QField) x
theorem q_le_trans {x y z : QField} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := gLe_trans (G := QField) h1 h2
theorem q_le_antisymm {x y : QField} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := gLe_antisymm (G := QField) h1 h2
theorem q_add_le_add {a b c d : QField} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  gAdd_le_add (G := QField) h1 h2

theorem q_zero_le_one : (0 : QField) ≤ (1 : QField) := by
  change QField.le (Quot.mk QRat.eqv ⟨0, 1, _⟩) (Quot.mk QRat.eqv ⟨1, 1, _⟩)
  rw [q_le_mk_iff]; unfold QRat.le; decide

theorem q_ofNat_zero : QField.ofNat 0 = (0 : QField) := rfl
theorem q_ofNat_one : QField.ofNat 1 = (1 : QField) := rfl

theorem q_ofNat_add (a b : Nat) : QField.ofNat (a + b) = QField.ofNat a + QField.ofNat b := by
  apply Quot.sound; unfold QRat.eqv QRat.add; simp

theorem q_ofNat_mul (a b : Nat) : QField.ofNat (a * b) = QField.ofNat a * QField.ofNat b := by
  apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_ofNat_nonneg (a : Nat) : (0 : QField) ≤ QField.ofNat a := by
  change QField.le (Quot.mk QRat.eqv ⟨0, 1, _⟩) (Quot.mk QRat.eqv ⟨(a : Int), 1, _⟩)
  rw [q_le_mk_iff]; unfold QRat.le; simp

theorem q_invNat_mul (k : Nat) (hk : 0 < k) :
    QField.ofNat k * QField.rat 1 k hk = (1 : QField) := by
  apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_pow_zero (x : QField) : QField.pow x 0 = 1 := rfl
theorem q_pow_one (x : QField) : QField.pow x 1 = x := q_one_mul x

theorem q_pow_nonneg {x : QField} (hx : (0 : QField) ≤ x) (k : Nat) :
    (0 : QField) ≤ QField.pow x k := by
  induction k with
  | zero => exact q_zero_le_one
  | succ k ih => exact q_mul_nonneg ih hx

theorem q_pow_mul (x y : QField) (k : Nat) :
    QField.pow (x * y) k = QField.pow x k * QField.pow y k := by
  induction k with
  | zero => symm; exact q_one_mul 1
  | succ k ih =>
      simp only [QField.pow, ih]; ac_rfl

theorem q_pow_add (x : QField) (a b : Nat) :
    QField.pow x (a + b) = QField.pow x a * QField.pow x b := by
  induction b with
  | zero => simp [QField.pow, q_mul_one]
  | succ b ih =>
      rw [Nat.add_succ]; simp only [QField.pow, ih]; ac_rfl

theorem q_pow_le_pow {x y : QField} (hx : (0 : QField) ≤ x) (hxy : x ≤ y) (k : Nat) :
    QField.pow x k ≤ QField.pow y k := by
  have hy : (0 : QField) ≤ y := q_le_trans hx hxy
  induction k with
  | zero => exact q_le_refl 1
  | succ k ih =>
      simp only [QField.pow]
      exact q_le_trans (q_mul_le_mul_of_nonneg_right ih hx)
                       (q_mul_le_mul_of_nonneg_left hxy (q_pow_nonneg hy k))

theorem q_add_pow_ge {a b : QField} (ha : (0 : QField) ≤ a) (hb : (0 : QField) ≤ b)
    (k : Nat) (hk : 1 ≤ k) :
    QField.pow a k + QField.pow b k ≤ QField.pow (a + b) k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp only [QField.pow, q_one_mul]; exact q_le_refl _
      | succ k' =>
          have ih' := ih (by omega)
          have hab : (0 : QField) ≤ a + b := by
            have := q_add_le_add ha hb; rw [q_zero_add] at this; exact this
          have h1 := q_mul_le_mul_of_nonneg_right ih' hab
          have hexp : (QField.pow a (k' + 1) + QField.pow b (k' + 1)) * (a + b) =
              (QField.pow a (k' + 2) + QField.pow b (k' + 2)) +
              (QField.pow a (k' + 1) * b + QField.pow b (k' + 1) * a) := by
            simp only [QField.pow, q_add_mul, q_mul_add]; ac_rfl
          have hcross : (0 : QField) ≤ QField.pow a (k' + 1) * b + QField.pow b (k' + 1) * a := by
            have h1c := q_mul_nonneg (q_pow_nonneg ha (k' + 1)) hb
            have h2c := q_mul_nonneg (q_pow_nonneg hb (k' + 1)) ha
            have h3c := q_add_le_add h1c h2c; rw [q_zero_add] at h3c; exact h3c
          have h2 : QField.pow a (k' + 2) + QField.pow b (k' + 2) ≤
                    (QField.pow a (k' + 1) + QField.pow b (k' + 1)) * (a + b) := by
            rw [hexp]
            have := q_add_le_add (q_le_refl (QField.pow a (k' + 2) + QField.pow b (k' + 2))) hcross
            rw [q_add_zero] at this; exact this
          exact q_le_trans h2 h1

def qSum : List QField → QField
  | [] => 0
  | x :: xs => x + qSum xs

theorem qSum_append (l1 l2 : List QField) : qSum (l1 ++ l2) = qSum l1 + qSum l2 := by
  induction l1 with
  | nil => simp [qSum, q_zero_add]
  | cons a as ih => simp only [List.cons_append, qSum, ih, q_add_assoc]

theorem qSum_nonneg {l : List QField} (h : ∀ x ∈ l, (0 : QField) ≤ x) : (0 : QField) ≤ qSum l := by
  induction l with
  | nil => exact q_le_refl 0
  | cons a as ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h3 := q_add_le_add h1 h2; rw [q_zero_add] at h3; exact h3

theorem qSum_le_qSum {α : Type} (l : List α) (f g : α → QField) (h : ∀ x ∈ l, f x ≤ g x) :
    qSum (l.map f) ≤ qSum (l.map g) := by
  induction l with
  | nil => exact q_le_refl 0
  | cons a as ih =>
      exact q_add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem qSum_mul_left {α : Type} (l : List α) (c : QField) (f : α → QField) :
    c * qSum (l.map f) = qSum (l.map fun x => c * f x) := by
  induction l with
  | nil => exact q_mul_zero c
  | cons a as ih => simp only [List.map_cons, qSum, q_mul_add, ih]

theorem qSum_mul_right {α : Type} (l : List α) (f : α → QField) (c : QField) :
    qSum (l.map f) * c = qSum (l.map fun x => f x * c) := by
  rw [q_mul_comm, qSum_mul_left]
  congr 1; apply List.map_congr_left; intro x _; exact q_mul_comm c (f x)

theorem qSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → QField) :
    qSum (la.map fun a => qSum (lb.map fun b => f a b)) =
    qSum (lb.map fun b => qSum (la.map fun a => f a b)) := by
  induction la with
  | nil =>
      simp only [List.map_nil, qSum]
      induction lb with
      | nil => rfl
      | cons b bs ihb => simp only [List.map_cons, qSum, q_zero_add]; exact ihb
  | cons a as iha =>
      simp only [List.map_cons, qSum, iha]
      clear iha
      induction lb with
      | nil => simp [qSum, q_zero_add]
      | cons b bs ihb =>
          simp only [List.map_cons, qSum]
          rw [← ihb]; ac_rfl

theorem qSum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → QField) :
    qSum ((l.flatMap f).map g) = qSum (l.map fun a => qSum ((f a).map g)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, qSum_append, List.map_cons, qSum, ih]

theorem qMem_le_qSum_of_nonneg {l : List QField} {x : QField}
    (hnn : ∀ y ∈ l, (0 : QField) ≤ y) (hx : x ∈ l) : x ≤ qSum l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      simp only [qSum]
      have ha : (0 : QField) ≤ a := hnn a (List.mem_cons_self ..)
      have has : ∀ y ∈ as, (0 : QField) ≤ y := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.mp hx with rfl | htail
      · have h := q_add_le_add (q_le_refl x) (qSum_nonneg has); rw [q_add_zero] at h; exact h
      · have h := q_add_le_add ha (ih has htail); rw [q_zero_add] at h; exact h

theorem qSum_le_length_mul_const {α : Type} (l : List α) (f : α → QField) (B : QField)
    (h : ∀ x ∈ l, f x ≤ B) :
    qSum (l.map f) ≤ QField.ofNat l.length * B := by
  induction l with
  | nil => simp [qSum, q_ofNat_zero, q_zero_mul]; exact q_le_refl 0
  | cons a as ih =>
      simp only [List.map_cons, qSum, List.length_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h3 := q_add_le_add h1 h2
      have hlen : QField.ofNat (as.length + 1) * B = B + QField.ofNat as.length * B := by
        rw [q_ofNat_add, q_add_mul, q_ofNat_one, q_one_mul, q_add_comm]
      rw [hlen]; exact h3

theorem qSum_pow_le_pow_sum {l : List QField} (hnn : ∀ x ∈ l, (0 : QField) ≤ x)
    (k : Nat) (hk : 1 ≤ k) :
    qSum (l.map fun x => QField.pow x k) ≤ QField.pow (qSum l) k := by
  induction l with
  | nil =>
      simp only [List.map_nil, qSum]
      exact q_pow_nonneg (q_le_refl 0) k
  | cons a as ih =>
      simp only [List.map_cons, qSum]
      have ha : (0 : QField) ≤ a := hnn a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, (0 : QField) ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
      have h1 := q_add_le_add (q_le_refl (QField.pow a k)) (ih has)
      have h2 := q_add_pow_ge ha (qSum_nonneg has) k hk
      exact q_le_trans h1 h2

abbrev QMat (n : Nat) := Fin n → Fin n → QField
abbrev QVec (n : Nat) := Fin n → QField

def qMatId (n : Nat) : QMat n := fun i j => if i = j then 1 else 0

def qMatMul {n : Nat} (A B : QMat n) : QMat n :=
  fun i j => qSum ((finList n).map fun k => A i k * B k j)

def qMatPow {n : Nat} (A : QMat n) : Nat → QMat n
  | 0 => qMatId n
  | k + 1 => qMatMul A (qMatPow A k)

def qMatVec {n : Nat} (A : QMat n) (v : QVec n) : QVec n :=
  fun i => qSum ((finList n).map fun j => A i j * v j)

def qMatTrace {n : Nat} (A : QMat n) : QField :=
  qSum ((finList n).map fun i => A i i)

def qMatNonneg {n : Nat} (A : QMat n) : Prop := ∀ i j : Fin n, (0 : QField) ≤ A i j

def qWalkProd {n : Nat} (M : QMat n) (start : Fin n) : List (Fin n) → QField
  | [] => 1
  | v :: vs => M start v * qWalkProd M v vs

def allWalksOfLen (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (finList n).flatMap fun v => (allWalksOfLen n k).map (fun rest => v :: rest)

theorem mem_allWalksOfLen {n : Nat} (st : List (Fin n)) :
    st ∈ allWalksOfLen n st.length := by
  induction st with
  | nil => exact List.mem_cons_self ..
  | cons v vs ih =>
      simp only [List.length_cons, allWalksOfLen, List.mem_flatMap, List.mem_map]
      exact ⟨v, mem_finList v, vs, ih, rfl⟩

theorem qWalkProd_nonneg {n : Nat} {M : QMat n} (hM : qMatNonneg M) (s : Fin n) (st : List (Fin n)) :
    (0 : QField) ≤ qWalkProd M s st := by
  induction st generalizing s with
  | nil => exact q_zero_le_one
  | cons v vs ih => exact q_mul_nonneg (hM s v) (ih v)

theorem qMatPow_nonneg {n : Nat} {M : QMat n} (hM : qMatNonneg M) (k : Nat) :
    qMatNonneg (qMatPow M k) := by
  induction k with
  | zero =>
      intro i j; unfold qMatPow qMatId; split
      · exact q_zero_le_one
      · exact q_le_refl 0
  | succ k ih =>
      intro i j; apply qSum_nonneg; intro x hx
      rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
      exact q_mul_nonneg (hM i r) (ih r j)

theorem qMatPow_eq_sum_walks {n : Nat} (M : QMat n) (k : Nat) (i j : Fin n) :
    qMatPow M k i j =
    qSum ((allWalksOfLen n k).map fun st => if walkEnd i st = j then qWalkProd M i st else 0) := by
  induction k generalizing i with
  | zero =>
      simp only [qMatPow, qMatId, allWalksOfLen, List.map_cons, List.map_nil, qSum, q_add_zero,
                 walkEnd, qWalkProd]
      rfl
  | succ k ih =>
      change qSum ((finList n).map fun v => M i v * qMatPow M k v j) = _
      simp only [allWalksOfLen]
      rw [qSum_flatMap]
      congr 1; apply List.map_congr_left; intro v _
      rw [ih v, qSum_mul_left, List.map_map]
      congr 1; apply List.map_congr_left; intro rest _
      simp only [Function.comp, walkEnd, qWalkProd]
      by_cases h : walkEnd v rest = j <;> simp [h, q_mul_zero]

/-- Theorem 7 (Universal `ℓ_k`–`ℓ_1` Superadditivity, Hadamard-Power Submultiplicativity, and
    Hadamard-Power Collatz-Wielandt Upper Bracket over `QField`):
    For ANY nonnegative rational matrix `M : QMat n`, positive integer `k ≥ 1`, and ALL `m : Nat`:
    (i) `∑ a_i^k ≤ (∑ a_i)^k` for every nonnegative list `a`;
    (ii) Entrywise Hadamard-power submultiplicativity: `(M^{∘k})^m_{ij} ≤ ((M^m)_{ij})^k`;
    (iii) Hadamard-power Collatz-Wielandt bracket: if `M v ≤ λ v` entrywise (`v ≥ 0, λ ≥ 0`),
          then `M^{∘k} (v^{∘k}) ≤ λ^k (v^{∘k})` entrywise! -/
theorem thm07_ell_p_superadditivity_and_hadamard_collatz_wielandt :
    (∀ (l : List QField) (k : Nat), (∀ x ∈ l, (0 : QField) ≤ x) → 1 ≤ k →
      qSum (l.map fun x => QField.pow x k) ≤ QField.pow (qSum l) k) ∧
    (∀ (n : Nat) (M : QMat n) (k m : Nat), qMatNonneg M → 1 ≤ k →
      ∀ i j : Fin n,
        qMatPow (fun a b => QField.pow (M a b) k) m i j ≤ QField.pow (qMatPow M m i j) k) ∧
    (∀ (n : Nat) (M : QMat n) (v : QVec n) (lam : QField) (k : Nat),
      qMatNonneg M → (∀ j, (0 : QField) ≤ v j) → (0 : QField) ≤ lam → 1 ≤ k →
      (∀ i, qMatVec M v i ≤ lam * v i) →
      ∀ i, qMatVec (fun a b => QField.pow (M a b) k) (fun j => QField.pow (v j) k) i ≤
           QField.pow lam k * QField.pow (v i) k) := by
  refine ⟨fun l k hnn hk => qSum_pow_le_pow_sum hnn k hk, ?_, ?_⟩
  · intro n M k m hM hk
    induction m with
    | zero =>
        intro i j
        simp only [qMatPow, qMatId]
        split
        · have h1 : ∀ r : Nat, QField.pow (1 : QField) r = 1 := fun r => by
            induction r with | zero => rfl | succ r ihr => simp [QField.pow, ihr, q_mul_one]
          rw [h1 k]; exact q_le_refl 1
        · exact q_pow_nonneg (q_le_refl 0) k
    | succ m ih =>
        intro i j
        change qSum ((finList n).map fun r => QField.pow (M i r) k * qMatPow (fun a b => QField.pow (M a b) k) m r j) ≤
               QField.pow (qSum ((finList n).map fun r => M i r * qMatPow M m r j)) k
        have hstep1 :
            qSum ((finList n).map fun r => QField.pow (M i r) k * qMatPow (fun a b => QField.pow (M a b) k) m r j) ≤
            qSum ((finList n).map fun r => QField.pow (M i r * qMatPow M m r j) k) := by
          apply qSum_le_qSum; intro r _
          rw [q_pow_mul]
          exact q_mul_le_mul_of_nonneg_left (ih r j) (q_pow_nonneg (hM i r) k)
        have hstep2 :
            qSum ((finList n).map fun r => QField.pow (M i r * qMatPow M m r j) k) ≤
            QField.pow (qSum ((finList n).map fun r => M i r * qMatPow M m r j)) k := by
          have hmap : ((finList n).map fun r => QField.pow (M i r * qMatPow M m r j) k) =
                      ((finList n).map fun r => M i r * qMatPow M m r j).map (fun x => QField.pow x k) := by
            rw [List.map_map]; rfl
          rw [hmap]
          apply qSum_pow_le_pow_sum _ k hk
          intro x hx; rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          exact q_mul_nonneg (hM i r) (qMatPow_nonneg hM m r j)
        exact q_le_trans hstep1 hstep2
  · intro n M v lam k hM hv hlam hk hcw i
    unfold qMatVec
    have h1 :
        qSum ((finList n).map fun j => QField.pow (M i j) k * QField.pow (v j) k) =
        qSum (((finList n).map fun j => M i j * v j).map fun x => QField.pow x k) := by
      rw [List.map_map]; congr 1; apply List.map_congr_left; intro j _; exact (q_pow_mul (M i j) (v j) k).symm
    rw [h1]
    have hnn : ∀ x ∈ (finList n).map fun j => M i j * v j, (0 : QField) ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact q_mul_nonneg (hM i j) (hv j)
    have h2 := qSum_pow_le_pow_sum hnn k hk
    have h3 : QField.pow (qSum ((finList n).map fun j => M i j * v j)) k ≤ QField.pow (lam * v i) k :=
      q_pow_le_pow (qSum_nonneg hnn) (hcw i) k
    rw [q_pow_mul] at h3
    exact q_le_trans h2 h3

/-- Theorem 8 (Diagonal Similarity Invariance, Row-Sum Power/Trace Ceiling, and Walk/Cycle Lower Bound):
    Over `QField` for ANY nonnegative matrix `M : QMat n`:
    (i) Exact diagonal similarity: if `d i * dInv i = 1` for all `i`, then for ALL `m : Nat`,
        `(D M D^{-1})^m_{ij} = d i * M^m_{ij} * dInv j` and `tr((D M D^{-1})^m) = tr(M^m)`;
    (ii) Row-sum ceiling: if every row sum `∑_j M i j ≤ R` (`0 ≤ R`), then for ALL `m : Nat`,
         every row sum of `M^m` is `≤ R^m`, every entry `M^m_{ij} ≤ R^m`, and `tr(M^m) ≤ n * R^m`;
    (iii) Exact walk & cycle lower bound: for EVERY walk `st` from `i` to `j` of length `L`,
          `qWalkProd M i st ≤ (M^L)_{ij}`, and for every closed walk at `c`, `qWalkProd M c st ≤ tr(M^L)`. -/
theorem thm08_diagonal_similarity_row_sum_and_cycle_lower_bound {n : Nat} (M : QMat n) :
    (∀ (d dInv : QVec n), (∀ i, d i * dInv i = 1) →
      let M' : QMat n := fun i j => d i * M i j * dInv j
      (∀ m i j, qMatPow M' m i j = d i * qMatPow M m i j * dInv j) ∧
      (∀ m, qMatTrace (qMatPow M' m) = qMatTrace (qMatPow M m))) ∧
    (qMatNonneg M → ∀ R : QField, (0 : QField) ≤ R →
      (∀ i, qSum ((finList n).map fun j => M i j) ≤ R) →
      (∀ m i, qSum ((finList n).map fun j => qMatPow M m i j) ≤ QField.pow R m) ∧
      (∀ m i j, qMatPow M m i j ≤ QField.pow R m) ∧
      (∀ m, qMatTrace (qMatPow M m) ≤ QField.ofNat n * QField.pow R m)) ∧
    (qMatNonneg M →
      (∀ (i : Fin n) (st : List (Fin n)), qWalkProd M i st ≤ qMatPow M st.length i (walkEnd i st)) ∧
      (∀ (c : Fin n) (st : List (Fin n)), walkEnd c st = c → qWalkProd M c st ≤ qMatTrace (qMatPow M st.length))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d dInv hdinv
    let M' : QMat n := fun i j => d i * M i j * dInv j
    have hpow : ∀ m i j, qMatPow M' m i j = d i * qMatPow M m i j * dInv j := by
      intro m; induction m with
      | zero =>
          intro i j; simp only [qMatPow, qMatId]
          split
          · next h => subst h; rw [q_mul_one, hdinv i]
          · rw [q_mul_zero, q_zero_mul]
      | succ m ih =>
          intro i j
          change qSum ((finList n).map fun k => (d i * M i k * dInv k) * qMatPow M' m k j) =
                 d i * qSum ((finList n).map fun k => M i k * qMatPow M m k j) * dInv j
          rw [qSum_mul_left, qSum_mul_right]
          congr 1; apply List.map_congr_left; intro k _
          rw [ih k j]
          calc d i * M i k * dInv k * (d k * qMatPow M m k j * dInv j)
              = (d i * (M i k * qMatPow M m k j) * dInv j) * (d k * dInv k) := by ac_rfl
            _ = d i * (M i k * qMatPow M m k j) * dInv j := by rw [hdinv k, q_mul_one]
    refine ⟨hpow, fun m => ?_⟩
    unfold qMatTrace; congr 1; apply List.map_congr_left; intro i _
    rw [hpow m i i]
    calc d i * qMatPow M m i i * dInv i = qMatPow M m i i * (d i * dInv i) := by ac_rfl
      _ = qMatPow M m i i := by rw [hdinv i, q_mul_one]
  · intro hM R hR hrow
    have hrow_pow : ∀ m i, qSum ((finList n).map fun j => qMatPow M m i j) ≤ QField.pow R m := by
      intro m; induction m with
      | zero =>
          intro i
          have hid : qSum ((finList n).map fun j => qMatId n i j) = 1 := by
            -- Sum of Kronecker delta over a nodup list containing `i` equals 1
            have hkr : ∀ (l : List (Fin n)), l.Pairwise (· ≠ ·) →
                qSum (l.map fun j => if i = j then (1 : QField) else 0) = if i ∈ l then 1 else 0 := by
              intro l hl; induction l with
              | nil => rfl
              | cons a as ihl =>
                  cases hl with
                  | cons ha has =>
                      simp only [List.map_cons, qSum, ihl has, List.mem_cons]
                      by_cases hia : i = a
                      · subst hia
                        have hnot : i ∉ as := fun hm => ha i hm rfl
                        simp [hnot, q_add_zero]
                      · simp [hia, q_zero_add]
            have hpw_fin : (finList n).Pairwise (· ≠ ·) := by
              unfold finList
              have hrange_pw : ∀ r : Nat, (List.range r).Pairwise (· ≠ ·) := by
                intro r; induction r with
                | zero => exact List.Pairwise.nil
                | succ r ihr =>
                    rw [List.range_succ, List.pairwise_append]
                    refine ⟨ihr, List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil, ?_⟩
                    intro x hx y hy; have := List.mem_range.mp hx
                    rcases List.mem_cons.mp hy with rfl | hnil
                    · omega
                    · exact False.elim (List.not_mem_nil hnil)
              -- Pairwise map along pmap
              have hpm : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n), l.Pairwise (· ≠ ·) →
                  (l.pmap (fun k hk => (⟨k, hk⟩ : Fin n)) hl).Pairwise (· ≠ ·) := by
                intro l; induction l with
                | nil => intro _ _; exact List.Pairwise.nil
                | cons a as ihp =>
                    intro hl hpw; cases hpw with
                    | cons ha has =>
                        simp only [List.pmap]
                        refine List.Pairwise.cons ?_ (ihp _ has)
                        intro y hy heq
                        rcases List.mem_pmap.mp hy with ⟨b, hb, rfl⟩
                        exact ha b hb (congrArg Fin.val heq)
              exact hpm (List.range n) (fun _ h => List.mem_range.mp h) (hrange_pw n)
            have := hkr (finList n) hpw_fin
            simp only [mem_finList, ite_true] at this
            exact this
          exact hid ▸ q_le_refl 1
      | succ m ih =>
          intro i
          change qSum ((finList n).map fun j => qSum ((finList n).map fun k => M i k * qMatPow M m k j)) ≤
                 QField.pow R m * R
          rw [qSum_swap]
          have h1 : qSum ((finList n).map fun k => qSum ((finList n).map fun j => M i k * qMatPow M m k j)) =
                    qSum ((finList n).map fun k => M i k * qSum ((finList n).map fun j => qMatPow M m k j)) := by
            congr 1; apply List.map_congr_left; intro k _; exact (qSum_mul_left _ _ _).symm
          rw [h1]
          have h2 : qSum ((finList n).map fun k => M i k * qSum ((finList n).map fun j => qMatPow M m k j)) ≤
                    qSum ((finList n).map fun k => M i k * QField.pow R m) :=
            qSum_le_qSum _ _ _ (fun k _ => q_mul_le_mul_of_nonneg_left (ih k) (hM i k))
          rw [← qSum_mul_right] at h2
          have h3 := q_mul_le_mul_of_nonneg_right (hrow i) (q_pow_nonneg hR m)
          rw [q_mul_comm R (QField.pow R m)] at h3
          exact q_le_trans h2 h3
    have hentry : ∀ m i j, qMatPow M m i j ≤ QField.pow R m := by
      intro m i j
      have h1 : qMatPow M m i j ≤ qSum ((finList n).map fun k => qMatPow M m i k) :=
        qMem_le_qSum_of_nonneg
          (fun x hx => by rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact qMatPow_nonneg hM m i k)
          (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)
      exact q_le_trans h1 (hrow_pow m i)
    have htr : ∀ m, qMatTrace (qMatPow M m) ≤ QField.ofNat n * QField.pow R m := by
      intro m; unfold qMatTrace
      have h1 := qSum_le_length_mul_const (finList n) (fun i => qMatPow M m i i) (QField.pow R m)
        (fun i _ => hentry m i i)
      rw [finList_length] at h1; exact h1
    exact ⟨hrow_pow, hentry, htr⟩
  · intro hM
    have hwalk : ∀ (i : Fin n) (st : List (Fin n)), qWalkProd M i st ≤ qMatPow M st.length i (walkEnd i st) := by
      intro i st
      rw [qMatPow_eq_sum_walks]
      have hmem : (if walkEnd i st = walkEnd i st then qWalkProd M i st else 0) ∈
          (allWalksOfLen n st.length).map (fun s => if walkEnd i s = walkEnd i st then qWalkProd M i s else 0) :=
        List.mem_map.mpr ⟨st, mem_allWalksOfLen st, rfl⟩
      simp only [ite_true] at hmem
      refine qMem_le_qSum_of_nonneg (fun y hy => ?_) hmem
      rcases List.mem_map.mp hy with ⟨s, _, rfl⟩
      split
      · exact qWalkProd_nonneg hM i s
      · exact q_le_refl 0
    refine ⟨hwalk, fun c st hclosed => ?_⟩
    have h1 := hwalk c st; rw [hclosed] at h1
    have h2 : qMatPow M st.length c c ≤ qMatTrace (qMatPow M st.length) :=
      qMem_le_qSum_of_nonneg
        (fun y hy => by rcases List.mem_map.mp hy with ⟨r, _, rfl⟩; exact qMatPow_nonneg hM st.length r r)
        (List.mem_map.mpr ⟨c, mem_finList c, rfl⟩)
    exact q_le_trans h1 h2

/-- Tight-edge indicator matrix `S_∞` (1 if `Abar i j = some w` with `w + u j - u i = 0`, else 0). -/
def tightMatrix {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (Abar : TMat G n) (u : TVec G n) : QMat n :=
  fun i j =>
    match Abar i j with
    | some w => if gLe (gSub (gAdd w (u j)) (u i)) gZero ∧ gLe gZero (gSub (gAdd w (u j)) (u i)) then 1 else 0
    | none => 0

/-- Critical-edge indicator matrix `A_crit` given any boolean mask `isCritB` certifying `isCritEdge`. -/
def critMatrix {n : Nat} (isCritB : Fin n → Fin n → Bool) : QMat n :=
  fun i j => if isCritB i j = true then 1 else 0

private def aexCounter : TMat Int 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0
  | 0, 1 => some 0
  | 1, 0 => some (-1)
  | _, _ => some 0

theorem q_zero_ne_one : (0 : QField) ≠ (1 : QField) := by
  intro h
  have hle : (1 : QField) ≤ (0 : QField) := by rw [h]; exact q_le_refl 0
  change QField.le (Quot.mk QRat.eqv ⟨1, 1, by omega⟩) (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) at hle
  rw [q_le_mk_iff] at hle; unfold QRat.le at hle; simp at hle

/-- Theorem 9 (Exact Tight-Subgraph vs. Critical-Subgraph Closed-Walk & Trace Identity + Explicit
    Counterexample Showing `S_∞ ≠ A_crit` Entrywise — Directly Resolving v1 Thm 3.1(c)):
    Given `Abar` with potential `u` (`Abar a b = some w → w + u b - u a ≤ 0`) and critical-edge
    indicator `isCritB` (`isCritB i j = true ↔ isCritEdge Abar i j`):
    (i) Exact closed-walk product equality: for EVERY vertex `c` and EVERY closed walk `st` (`walkEnd c st = c`),
        `qWalkProd (tightMatrix Abar u) c st = qWalkProd (critMatrix isCritB) c st`;
    (ii) Exact diagonal & trace equality for ALL `k : Nat`:
         `qMatPow (tightMatrix Abar u) k c c = qMatPow (critMatrix isCritB) k c c` and
         `qMatTrace (qMatPow (tightMatrix Abar u) k) = qMatTrace (qMatPow (critMatrix isCritB) k)`;
    (iii) Explicit 2×2 counterexample (`A = [[0, 0], [-1, 0]]`, `u = (0, 0)`): edge `(0, 1)` is tight
          (`tightMatrix = 1`) yet NOT critical (`¬ isCritEdge Abar 0 1`), proving `S_∞ ≠ A_crit`
          entrywise while their traces match for EVERY `k`! -/
theorem thm09_tight_subgraph_trace_identity_and_off_cycle_counterexample :
    (∀ {G : Type} [LinOrdAddCommGroup G] {n : Nat} (Abar : TMat G n) (u : TVec G n)
      (isCritB : Fin n → Fin n → Bool),
      (∀ a b w, Abar a b = some w → gLe (gSub (gAdd w (u b)) (u a)) gZero) →
      (∀ a b, isCritB a b = true ↔ isCritEdge Abar a b) →
      (∀ (c : Fin n) (st : List (Fin n)), walkEnd c st = c →
        qWalkProd (tightMatrix Abar u) c st = qWalkProd (critMatrix isCritB) c st) ∧
      (∀ (k : Nat) (c : Fin n),
        qMatPow (tightMatrix Abar u) k c c = qMatPow (critMatrix isCritB) k c c) ∧
      (∀ k : Nat,
        qMatTrace (qMatPow (tightMatrix Abar u) k) = qMatTrace (qMatPow (critMatrix isCritB) k))) ∧
    (tightMatrix aexCounter (fun _ => (0 : Int)) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 ∧
      ¬ isCritEdge aexCounter ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  constructor
  · intro G _ n Abar u isCritB hpot hcrit
    have h2 := thm02_walk_telescoping_and_critical_edge_potential Abar u gZero hpot
    -- Helper: characterization of `tightMatrix Abar u a b`
    have htight_val : ∀ a b,
        (tightMatrix Abar u a b = 1 ∧ ∃ w, Abar a b = some w ∧ gSub (gAdd w (u b)) (u a) = gZero) ∨
        (tightMatrix Abar u a b = 0 ∧ ¬ ∃ w, Abar a b = some w ∧ gSub (gAdd w (u b)) (u a) = gZero) := by
      intro a b; unfold tightMatrix
      cases ha : Abar a b with
      | none =>
          right; exact ⟨rfl, fun ⟨w, hw, _⟩ => by cases hw⟩
      | some w =>
          dsimp only
          by_cases heq : gLe (gSub (gAdd w (u b)) (u a)) gZero ∧ gLe gZero (gSub (gAdd w (u b)) (u a))
          · left; rw [ite_eq_left_iff.mpr (fun h => False.elim (h heq))]
            exact ⟨rfl, w, rfl, gLe_antisymm heq.1 heq.2⟩
          · right; rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h))]
            refine ⟨rfl, fun ⟨w', hw', h0⟩ => heq ?_⟩
            have hw : w = w' := Option.some.inj hw'
            subst hw; rw [h0]; exact ⟨gLe_refl _, gLe_refl _⟩
    have hcrit_imp_tight : ∀ a b, isCritB a b = true → tightMatrix Abar u a b = 1 := by
      intro a b hb
      rcases (hcrit a b).mp hb with ⟨c, st, hend, hwt, hmem⟩
      have hte := h2.2.2.1 c st gZero hend hwt (gNsmul_zero_val st.length).symm (a, b) hmem
      rcases htight_val a b with ⟨h1, _⟩ | ⟨_, hno⟩
      · exact h1
      · exact False.elim (hno hte)
    have hprod_eq_01 : ∀ (M : QMat n) (h01 : ∀ a b, M a b = 0 ∨ M a b = 1) (s : Fin n) (st : List (Fin n)),
        (qWalkProd M s st = 1 ↔ ∀ e ∈ walkEdges s st, M e.1 e.2 = 1) ∧
        (qWalkProd M s st = 0 ∨ qWalkProd M s st = 1) := by
      intro M h01 s st
      induction st generalizing s with
      | nil =>
          refine ⟨⟨fun _ e he => False.elim (List.not_mem_nil he), fun _ => rfl⟩, Or.inr rfl⟩
      | cons v vs ih =>
          rcases ih v with ⟨ihiff, ih01⟩
          rcases h01 s v with h0 | h1
          · have hp0 : qWalkProd M s (v :: vs) = 0 := by simp [qWalkProd, h0, q_zero_mul]
            refine ⟨⟨fun h => False.elim (q_zero_ne_one (hp0 ▸ h)), fun hall => ?_⟩, Or.inl hp0⟩
            have hsv := hall (s, v) (List.mem_cons_self ..)
            rw [h0] at hsv; exact False.elim (q_zero_ne_one hsv)
          · have hp : qWalkProd M s (v :: vs) = qWalkProd M v vs := by simp [qWalkProd, h1, q_one_mul]
            rw [hp]
            refine ⟨⟨fun h e he => ?_, fun hall => ihiff.mpr (fun e he => hall e (List.mem_cons_of_mem _ he))⟩, ih01⟩
            rcases List.mem_cons.mp he with rfl | htail
            · exact h1
            · exact ihiff.mp h e htail
    have h01_T : ∀ a b, tightMatrix Abar u a b = 0 ∨ tightMatrix Abar u a b = 1 := fun a b =>
      (htight_val a b).elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
    have h01_C : ∀ a b, critMatrix isCritB a b = 0 ∨ critMatrix isCritB a b = 1 := fun a b => by
      unfold critMatrix; cases isCritB a b <;> simp
    have hclosed : ∀ (c : Fin n) (st : List (Fin n)), walkEnd c st = c →
        qWalkProd (tightMatrix Abar u) c st = qWalkProd (critMatrix isCritB) c st := by
      intro c st hend
      have hT := hprod_eq_01 (tightMatrix Abar u) h01_T c st
      have hC := hprod_eq_01 (critMatrix isCritB) h01_C c st
      have hiff : (∀ e ∈ walkEdges c st, tightMatrix Abar u e.1 e.2 = 1) ↔
                  (∀ e ∈ walkEdges c st, critMatrix isCritB e.1 e.2 = 1) := by
        constructor
        · intro hallT e he
          have hall_tight : ∀ e' ∈ walkEdges c st,
              ∃ w, Abar e'.1 e'.2 = some w ∧ gSub (gAdd w (u e'.2)) (u e'.1) = gZero := by
            intro e' he'
            have h1 := hallT e' he'
            rcases htight_val e'.1 e'.2 with ⟨_, hex⟩ | ⟨h0, _⟩
            · exact hex
            · rw [h0] at h1; exact False.elim (q_zero_ne_one h1)
          have hwt := h2.2.2.2 c st hend hall_tight
          rw [gNsmul_zero_val] at hwt
          have hc : isCritEdge Abar e.1 e.2 := ⟨c, st, hend, hwt, he⟩
          unfold critMatrix; rw [(hcrit e.1 e.2).mpr hc]; rfl
        · intro hallC e he
          have hce := hallC e he
          unfold critMatrix at hce
          cases hb : isCritB e.1 e.2 with
          | false =>
              rw [hb] at hce; simp at hce; exact False.elim (q_zero_ne_one hce)
          | true => exact hcrit_imp_tight e.1 e.2 hb
      rcases hT.2 with hT0 | hT1
      · rcases hC.2 with hC0 | hC1
        · rw [hT0, hC0]
        · have h1 := hT.1.mpr (hiff.mpr (hC.1.mp hC1)); rw [h1, hC1]
      · have h1 := hC.1.mpr (hiff.mp (hT.1.mp hT1)); rw [hT1, h1]
    have hdiag : ∀ (k : Nat) (c : Fin n),
        qMatPow (tightMatrix Abar u) k c c = qMatPow (critMatrix isCritB) k c c := by
      intro k c
      rw [qMatPow_eq_sum_walks, qMatPow_eq_sum_walks]
      congr 1; apply List.map_congr_left; intro st _
      split
      · next hend => exact hclosed c st hend
      · rfl
    refine ⟨hclosed, hdiag, fun k => ?_⟩
    unfold qMatTrace; congr 1; apply List.map_congr_left; intro c _; exact hdiag k c
  · -- Explicit 2×2 counterexample: aexCounter = [[0, 0], [-1, 0]], uex = (0, 0)
    constructor
    · unfold tightMatrix aexCounter
      dsimp only
      exact ite_eq_left_iff.mpr (fun h => False.elim (h ⟨Int.le_refl 0, Int.le_refl 0⟩))
    · intro ⟨c, st, hend, hwt, hmem⟩
      have hwalk_le : ∀ (s : Fin 2) (l : List (Fin 2)) (w : Int),
          walkWeight aexCounter s l = some w →
          w ≤ (if s.val = 1 ∧ (walkEnd s l).val = 0 then (-1 : Int) else 0) := by
        intro s l; induction l generalizing s with
        | nil =>
            intro w hw; have hw0 : w = 0 := (Option.some.inj hw).symm; subst hw0
            have hs : s.val = 0 ∨ s.val = 1 := by omega
            rcases hs with hs0 | hs1
            · simp [walkEnd, hs0]
            · simp [walkEnd, hs1]
        | cons v vs ih =>
            intro w hw
            simp only [walkWeight] at hw
            cases h1 : aexCounter s v with
            | none => rw [h1] at hw; cases hw
            | some w1 =>
                cases h2 : walkWeight aexCounter v vs with
                | none => rw [h1, h2] at hw; cases hw
                | some w2 =>
                    rw [h1, h2] at hw
                    have hweq : w1 + w2 = w := Option.some.inj hw
                    have ih2 := ih v w2 h2
                    simp only [walkEnd]
                    have hs : s.val = 0 ∨ s.val = 1 := by omega
                    have hv : v.val = 0 ∨ v.val = 1 := by omega
                    have he : (walkEnd v vs).val = 0 ∨ (walkEnd v vs).val = 1 := by omega
                    rcases hs with hs0 | hs1 <;> rcases hv with hv0 | hv1 <;> rcases he with he0 | he1
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs0, hv0] at h1; exact h1.symm
                      simp [hs0, hv0, he0] at ih2 ⊢; omega
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs0, hv0] at h1; exact h1.symm
                      simp [hs0, hv0, he1] at ih2 ⊢; omega
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs0, hv1] at h1; exact h1.symm
                      simp [hs0, hv1, he0] at ih2 ⊢; omega
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs0, hv1] at h1; exact h1.symm
                      simp [hs0, hv1, he1] at ih2 ⊢; omega
                    · have : w1 = -1 := by unfold aexCounter at h1; simp [hs1, hv0] at h1; exact h1.symm
                      simp [hs1, hv0, he0] at ih2 ⊢; omega
                    · have : w1 = -1 := by unfold aexCounter at h1; simp [hs1, hv0] at h1; exact h1.symm
                      simp [hs1, hv0, he1] at ih2 ⊢; omega
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs1, hv1] at h1; exact h1.symm
                      simp [hs1, hv1, he0] at ih2 ⊢; omega
                    · have : w1 = 0 := by unfold aexCounter at h1; simp [hs1, hv1] at h1; exact h1.symm
                      simp [hs1, hv1, he1] at ih2 ⊢; omega
      have hsplit_edge : ∀ (s : Fin 2) (l : List (Fin 2)),
          (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ walkEdges s l →
          ∃ (p q : List (Fin 2)), l = p ++ ⟨1, by omega⟩ :: q ∧ walkEnd s p = ⟨0, by omega⟩ := by
        intro s l; induction l generalizing s with
        | nil => intro h; exact False.elim (List.not_mem_nil h)
        | cons v vs ih =>
            intro h
            rcases List.mem_cons.mp h with heq | htail
            · have hs0 : s = ⟨0, by omega⟩ := (congrArg Prod.fst heq).symm
              have hv1 : v = ⟨1, by omega⟩ := (congrArg Prod.snd heq).symm
              subst hv1; exact ⟨[], vs, rfl, hs0⟩
            · rcases ih v htail with ⟨p, q, hl, hp⟩
              exact ⟨v :: p, q, by simp [hl], hp⟩
      rcases hsplit_edge c st hmem with ⟨p, q, hst, hpend⟩
      rw [hst] at hend hwt
      rw [walkEnd_append, hpend] at hend
      simp only [walkEnd] at hend
      rw [walkWeight_append, hpend] at hwt
      simp only [walkWeight] at hwt
      have h01 : aexCounter ⟨0, by omega⟩ ⟨1, by omega⟩ = some 0 := rfl
      rw [h01] at hwt
      cases hp : walkWeight aexCounter c p with
      | none => rw [hp] at hwt; cases hwt
      | some wp =>
          cases hq : walkWeight aexCounter ⟨1, by omega⟩ q with
          | none => rw [hp, hq] at hwt; simp [tMul, tOne] at hwt
          | some wq =>
              rw [hp, hq] at hwt
              have hsum : wp + (0 + wq) = 0 := Option.some.inj hwt
              have hwp := hwalk_le c p wp hp
              have hwq := hwalk_le ⟨1, by omega⟩ q wq hq
              rw [hpend] at hwp
              rw [hend] at hwq
              have hc : c.val = 0 ∨ c.val = 1 := by omega
              rcases hc with hc0 | hc1
              · simp [hc0] at hwp hwq; omega
              · simp [hc1] at hwp hwq; omega

/-- Newton elementary symmetric polynomial coefficients `e_k` defined recursively from power sums `p_r`:
    `e_0 = 1`, `(k+1) e_{k+1} = ∑_{j=0}^k (-1)^j e_{k-j} p_{j+1}`. -/
def newtonE (p : Nat → QField) : Nat → QField
  | 0 => 1
  | k + 1 =>
      QField.rat 1 (k + 1) (Nat.succ_pos k) *
        qSum ((List.range (k + 1)).map fun j =>
          (if j % 2 = 0 then (1 : QField) else -1) * newtonE p (k - j) * p (j + 1))

/-- Characteristic polynomial evaluated at `x : QField` from Newton coefficients `newtonE p`. -/
def charPolyVal (p : Nat → QField) (n : Nat) (x : QField) : QField :=
  qSum ((List.range (n + 1)).map fun m =>
    (if m % 2 = 0 then (1 : QField) else -1) * newtonE p m * QField.pow x (n - m))

/-- Theorem 10 (Newton Identities & Equal-Traces Imply Identical Characteristic Polynomials):
    Over `QField`:
    (i) Exact Newton recurrence: `(k + 1) * e_{k+1}(p) = ∑_{j=0}^k (-1)^j e_{k-j}(p) p_{j+1}` for all `k`;
    (ii) Exact uniqueness: if `p1 r = p2 r` for all `1 ≤ r ≤ n`, then `newtonE p1 m = newtonE p2 m`
         for all `m ≤ n` AND `charPolyVal p1 n x = charPolyVal p2 n x` for ALL `x : QField`;
    (iii) Direct spectral-invariance corollary for `thm09`: `S_∞` (`tightMatrix`) and `A_crit`
          (`critMatrix`) have IDENTICAL characteristic polynomials at EVERY `x : QField`! -/
theorem thm10_newton_identities_equal_traces_equal_charpoly :
    (∀ (p : Nat → QField) (k : Nat),
      QField.ofNat (k + 1) * newtonE p (k + 1) =
      qSum ((List.range (k + 1)).map fun j =>
        (if j % 2 = 0 then (1 : QField) else -1) * newtonE p (k - j) * p (j + 1))) ∧
    (∀ (p1 p2 : Nat → QField) (n : Nat),
      (∀ r, 1 ≤ r → r ≤ n → p1 r = p2 r) →
      (∀ m, m ≤ n → newtonE p1 m = newtonE p2 m) ∧
      (∀ x : QField, charPolyVal p1 n x = charPolyVal p2 n x)) ∧
    (∀ {G : Type} [LinOrdAddCommGroup G] {n : Nat} (Abar : TMat G n) (u : TVec G n)
      (isCritB : Fin n → Fin n → Bool),
      (∀ a b w, Abar a b = some w → gLe (gSub (gAdd w (u b)) (u a)) gZero) →
      (∀ a b, isCritB a b = true ↔ isCritEdge Abar a b) →
      ∀ x : QField,
        charPolyVal (fun r => qMatTrace (qMatPow (tightMatrix Abar u) r)) n x =
        charPolyVal (fun r => qMatTrace (qMatPow (critMatrix isCritB) r)) n x) := by
  have hrec : ∀ (p : Nat → QField) (k : Nat),
      QField.ofNat (k + 1) * newtonE p (k + 1) =
      qSum ((List.range (k + 1)).map fun j =>
        (if j % 2 = 0 then (1 : QField) else -1) * newtonE p (k - j) * p (j + 1)) := by
    intro p k; simp only [newtonE]
    rw [← q_mul_assoc, q_invNat_mul (k + 1) (Nat.succ_pos k), q_one_mul]
  have huniq : ∀ (p1 p2 : Nat → QField) (n : Nat),
      (∀ r, 1 ≤ r → r ≤ n → p1 r = p2 r) →
      (∀ m, m ≤ n → newtonE p1 m = newtonE p2 m) ∧
      (∀ x : QField, charPolyVal p1 n x = charPolyVal p2 n x) := by
    intro p1 p2 n hp
    have heq : ∀ m, m ≤ n → newtonE p1 m = newtonE p2 m := by
      intro m
      suffices hstrong : ∀ B m, m ≤ B → m ≤ n → newtonE p1 m = newtonE p2 m from hstrong m m (Nat.le_refl m)
      intro B; induction B with
      | zero =>
          intro m' hm _
          cases m' with
          | zero => simp [newtonE]
          | succ _ => omega
      | succ B ih =>
          intro m hm hmn
          cases m with
          | zero => simp [newtonE]
          | succ k =>
              simp only [newtonE]; congr 2; apply List.map_congr_left; intro j hj
              have hjlt : j < k + 1 := List.mem_range.mp hj
              rw [ih (k - j) (by omega) (by omega), hp (j + 1) (by omega) (by omega)]
    refine ⟨heq, fun x => ?_⟩
    unfold charPolyVal; congr 1; apply List.map_congr_left; intro m hm
    rw [heq m (by have := List.mem_range.mp hm; omega)]
  refine ⟨hrec, huniq, fun Abar u isCritB hpot hcrit x => ?_⟩
  have htr := (thm09_tight_subgraph_trace_identity_and_off_cycle_counterexample.1 Abar u isCritB hpot hcrit).2.2
  exact (huniq _ _ _ (fun r _ _ => htr r)).2 x

/-- Exponential / Maslov homomorphism `E : G → QField` (`E(0) = 1`, `E ≥ 0`, `E(a+b) = E(a)*E(b)`, monotone). -/
structure MaslovExp (G : Type) [LinOrdAddCommGroup G] where
  eval : G → QField
  eval_zero : eval gZero = 1
  eval_nonneg : ∀ a, (0 : QField) ≤ eval a
  eval_add : ∀ a b, eval (gAdd a b) = eval a * eval b
  eval_mono : ∀ {a b}, gLe a b → eval a ≤ eval b

/-- Maslov dequantization matrix `M_E(i, j) = E(A_{ij})` (`0` if `A_{ij} = -∞`). -/
def maslovMat {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (E : MaslovExp G) (A : TMat G n) : QMat n :=
  fun i j => match A i j with | some w => E.eval w | none => 0

/-- Theorem 11 (Exact Non-Asymptotic Maslov Dequantization Sandwich over ANY `LinOrdAddCommGroup G`):
    For ANY exponential scale `E : MaslovExp G` and ANY matrix `A : TMat G n` (`n ≥ 1`):
    (i) Exact walk-product homomorphism: if `walkWeight A i st = some w`, then `qWalkProd (maslovMat E A) i st = E.eval w`
        (and `0` if `walkWeight A i st = none`);
    (ii) Exact entrywise non-asymptotic sandwich for ALL `k ≥ 1`, `i, j`:
         - Lower bound: `tMatPow A k i j = some w → E.eval w ≤ (M_E^k)_{ij}`;
         - Upper bound: `tMatPow A k i j = some W → (M_E^k)_{ij} ≤ n^{k-1} * E.eval W`;
    (iii) Exact potential-rescaled trace & cycle sandwich: given potential `u` with `A a b + u b - u a ≤ μ`:
         - Every diagonal `(M_E^k)_{ii} ≤ n^k * E(k • μ)` and `tr(M_E^k) ≤ n^{k+1} * E(k • μ)`;
         - Every critical cycle `C` of length `L` at `c` satisfies `E(L • μ) ≤ (M_E^L)_{cc} ≤ tr(M_E^L)`! -/
theorem thm11_exact_maslov_dequantization_sandwich {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (E : MaslovExp G) (A : TMat G n) :
    let M := maslovMat E A
    (∀ (i : Fin n) (st : List (Fin n)),
      qWalkProd M i st = match walkWeight A i st with | some w => E.eval w | none => 0) ∧
    (∀ (k : Nat) (i j : Fin n) (w : G),
      tMatPow A k i j = some w → E.eval w ≤ qMatPow M k i j) ∧
    (∀ (k : Nat) (i j : Fin n) (W : G),
      1 ≤ k → tMatPow A k i j = some W →
      qMatPow M k i j ≤ QField.ofNat (n ^ (k - 1)) * E.eval W) ∧
    (∀ (u : TVec G n) (μ : G),
      (∀ a b w, A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ) →
      (∀ k i, qMatPow M k i i ≤ QField.ofNat (n ^ k) * E.eval (gNsmul k μ)) ∧
      (∀ k, qMatTrace (qMatPow M k) ≤ QField.ofNat (n ^ (k + 1)) * E.eval (gNsmul k μ)) ∧
      (∀ c st, walkEnd c st = c → walkWeight A c st = some (gNsmul st.length μ) →
        E.eval (gNsmul st.length μ) ≤ qMatPow M st.length c c ∧
        qMatPow M st.length c c ≤ qMatTrace (qMatPow M st.length))) := by
  let M := maslovMat E A
  have hMnn : qMatNonneg M := by
    intro i j; unfold M maslovMat; cases A i j with
    | none => exact q_le_refl 0
    | some w => exact E.eval_nonneg w
  have hwalk_hom : ∀ (i : Fin n) (st : List (Fin n)),
      qWalkProd M i st = match walkWeight A i st with | some w => E.eval w | none => 0 := by
    intro i st; induction st generalizing i with
    | nil => exact E.eval_zero.symm
    | cons v vs ih =>
        simp only [qWalkProd, walkWeight, ih v]
        unfold M maslovMat
        cases ha : A i v with
        | none => simp [tMul, q_zero_mul]
        | some w1 =>
            cases hw : walkWeight A v vs with
            | none => simp [tMul, q_mul_zero]
            | some w2 => simp [tMul, E.eval_add]
  have hlo : ∀ (k : Nat) (i j : Fin n) (w : G),
      tMatPow A k i j = some w → E.eval w ≤ qMatPow M k i j := by
    intro k i j w hp
    rcases tMatPow_eq_some_exists_walk A k i j w hp with ⟨st, hlen, hend, hwt⟩
    have h1 := (thm08_diagonal_similarity_row_sum_and_cycle_lower_bound M).2.2 hMnn |>.1 i st
    rw [hlen, hend, hwalk_hom, hwt] at h1; exact h1
  have hup : ∀ (k : Nat) (i j : Fin n) (W : G),
      1 ≤ k → tMatPow A k i j = some W →
      qMatPow M k i j ≤ QField.ofNat (n ^ (k - 1)) * E.eval W := by
    -- Induction on `k`: for `k = 1`, `M i j = E.eval W`; for `k + 1`, `M^{k+1} i j = ∑_r M i r * M^k r j`!
    -- Even cleaner: count walks ending at `j` of length `k` = `n^(k-1)` via `allWalksOfLen`!
    intro k i j W hk hW
    -- Build the exact list of `n^(k-1)` length-`k` walks ending at `j`: `st' ++ [j]` for `st' ∈ allWalksOfLen n (k-1)`!
    have hall_len : ∀ m : Nat, (allWalksOfLen n m).length = n ^ m := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
          simp only [allWalksOfLen, List.length_flatMap]
          have hsum_const : ∀ (l : List (Fin n)) (c : Nat),
              (l.map fun _ => c).sum = l.length * c := by
            intro l c; induction l with
            | nil => simp
            | cons _ as ihl => simp [ihl, Nat.succ_mul, Nat.add_comm]
          have hmap : ((finList n).map fun v => ((allWalksOfLen n m).map (fun rest => v :: rest)).length) =
                      ((finList n).map fun _ => n ^ m) := by
            apply List.map_congr_left; intro _ _; rw [List.length_map, ihm]
          rw [hmap, hsum_const, finList_length, Nat.pow_succ, Nat.mul_comm]
    -- Show `qMatPow M (m + 1) i j = qSum ((allWalksOfLen n m).map fun p => qWalkProd M i (p ++ [j]))`
    have hpow_end : ∀ (m : Nat) (a b : Fin n),
        qMatPow M (m + 1) a b = qSum ((allWalksOfLen n m).map fun p => qWalkProd M a (p ++ [b])) := by
      intro m; induction m with
      | zero =>
          intro a b
          simp only [qMatPow, allWalksOfLen, List.map_cons, List.map_nil, List.nil_append,
                     qSum, q_add_zero, qWalkProd, q_mul_one]
          -- `qMatMul M (qMatId n) a b = M a b`
          unfold qMatMul
          have hkr : ∀ (l : List (Fin n)), l.Pairwise (· ≠ ·) →
              qSum (l.map fun r => M a r * if r = b then (1 : QField) else 0) = if b ∈ l then M a b else 0 := by
            intro l hl; induction l with
            | nil => rfl
            | cons x xs ihl =>
                cases hl with
                | cons hx hxs =>
                    simp only [List.map_cons, qSum, ihl hxs, List.mem_cons]
                    by_cases hxb : x = b
                    · subst hxb
                      have hnot : x ∉ xs := fun hm => hx x hm rfl
                      simp [hnot, q_mul_one, q_add_zero]
                    · have hbx : b ≠ x := fun h => hxb h.symm
                      simp [hxb, hbx, q_mul_zero, q_zero_add]
          have hpw_fin : (finList n).Pairwise (· ≠ ·) := by
            unfold finList
            have hrange_pw : ∀ r : Nat, (List.range r).Pairwise (· ≠ ·) := by
              intro r; induction r with
              | zero => exact List.Pairwise.nil
              | succ r ihr =>
                  rw [List.range_succ, List.pairwise_append]
                  refine ⟨ihr, List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil, ?_⟩
                  intro x hx y hy; have := List.mem_range.mp hx
                  rcases List.mem_cons.mp hy with rfl | hnil
                  · omega
                  · exact False.elim (List.not_mem_nil hnil)
            have hpm : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n), l.Pairwise (· ≠ ·) →
                (l.pmap (fun k hk => (⟨k, hk⟩ : Fin n)) hl).Pairwise (· ≠ ·) := by
              intro l; induction l with
              | nil => intro _ _; exact List.Pairwise.nil
              | cons x xs ihp =>
                  intro hl hpw; cases hpw with
                  | cons hx hxs =>
                      simp only [List.pmap]
                      refine List.Pairwise.cons ?_ (ihp _ hxs)
                      intro y hy heq
                      rcases List.mem_pmap.mp hy with ⟨z, hz, rfl⟩
                      exact hx z hz (congrArg Fin.val heq)
            exact hpm (List.range n) (fun _ h => List.mem_range.mp h) (hrange_pw n)
          have h1 := hkr (finList n) hpw_fin
          simp only [mem_finList, ite_true] at h1
          exact h1
      | succ m ihm =>
          intro a b
          change qSum ((finList n).map fun v => M a v * qMatPow M (m + 1) v b) = _
          simp only [allWalksOfLen]
          rw [qSum_flatMap]
          congr 1; apply List.map_congr_left; intro v _
          rw [ihm v b, qSum_mul_left, List.map_map]; rfl
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [hpow_end m i j]
        have hlen_p : ∀ r : Nat, ∀ p ∈ allWalksOfLen n r, p.length = r := by
          intro r; induction r with
          | zero =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hnil
              · rfl
              · exact False.elim (List.not_mem_nil hnil)
          | succ r ihr =>
              intro p hp
              simp only [allWalksOfLen, List.mem_flatMap, List.mem_map] at hp
              rcases hp with ⟨v, _, rest, hrest, rfl⟩
              simp [ihr rest hrest]
        have hbound : ∀ p ∈ allWalksOfLen n m, qWalkProd M i (p ++ [j]) ≤ E.eval W := by
          intro p hp
          rw [hwalk_hom]
          have hle_pow := walkWeight_le_tMatPow A i (p ++ [j])
          have hlen1 : (p ++ [j]).length = m + 1 := by simp [hlen_p m p hp]
          have hend1 : walkEnd i (p ++ [j]) = j := by rw [walkEnd_append]; rfl
          rw [hlen1, hend1, hW] at hle_pow
          cases hwp : walkWeight A i (p ++ [j]) with
          | none => exact E.eval_nonneg W
          | some wp => rw [hwp] at hle_pow; exact E.eval_mono hle_pow
        have hsum := qSum_le_length_mul_const (allWalksOfLen n m) (fun p => qWalkProd M i (p ++ [j])) (E.eval W) hbound
        rw [hall_len m] at hsum; exact hsum
  refine ⟨hwalk_hom, hlo, hup, ?_⟩
  · intro u μ hpot
    have hE_inv : ∀ a : G, E.eval a * E.eval (gNeg a) = 1 := fun a => by
      rw [← E.eval_add, gAdd_right_neg, E.eval_zero]
    have hE_nsmul : ∀ (k : Nat) (x : G), E.eval (gNsmul k x) = QField.pow (E.eval x) k := by
      intro k x; induction k with
      | zero => exact E.eval_zero
      | succ k ih => rw [gNsmul_succ, E.eval_add, ih]; simp [QField.pow, q_mul_comm]
    let d : QVec n := fun i => E.eval (gNeg (u i))
    let dInv : QVec n := fun i => E.eval (u i)
    have hdinv : ∀ i, d i * dInv i = 1 := fun i => by
      unfold d dInv; rw [q_mul_comm]; exact hE_inv (u i)
    let M' : QMat n := fun i j => d i * M i j * dInv j
    have hM'nn : qMatNonneg M' := fun i j =>
      q_mul_nonneg (q_mul_nonneg (E.eval_nonneg _) (hMnn i j)) (E.eval_nonneg _)
    have hM'row : ∀ i, qSum ((finList n).map fun j => M' i j) ≤ QField.ofNat n * E.eval μ := by
      intro i
      have h1 := qSum_le_length_mul_const (finList n) (fun j => M' i j) (E.eval μ) (fun j _ => by
        unfold M' M maslovMat d dInv
        cases ha : A i j with
        | none => rw [q_mul_zero, q_zero_mul]; exact E.eval_nonneg μ
        | some w =>
            have hle := hpot i j w ha
            have heq : E.eval (gNeg (u i)) * E.eval w * E.eval (u j) = E.eval (gSub (gAdd w (u j)) (u i)) := by
              unfold gSub; rw [E.eval_add, E.eval_add]; ac_rfl
            rw [heq]; exact E.eval_mono hle)
      rw [finList_length] at h1; exact h1
    have h8sim := (thm08_diagonal_similarity_row_sum_and_cycle_lower_bound M).1 d dInv hdinv
    have h8row := (thm08_diagonal_similarity_row_sum_and_cycle_lower_bound M').2.1 hM'nn
      (QField.ofNat n * E.eval μ) (q_mul_nonneg (q_ofNat_nonneg n) (E.eval_nonneg μ)) hM'row
    have hpow_nat : ∀ k : Nat, QField.pow (QField.ofNat n) k = QField.ofNat (n ^ k) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [QField.pow, ih, Nat.pow_succ, q_ofNat_mul]
    have hdiag : ∀ k i, qMatPow M k i i ≤ QField.ofNat (n ^ k) * E.eval (gNsmul k μ) := by
      intro k i
      have hsim_eq : qMatPow M' k i i = qMatPow M k i i := by
        rw [h8sim.1 k i i]
        calc d i * qMatPow M k i i * dInv i = qMatPow M k i i * (d i * dInv i) := by ac_rfl
          _ = qMatPow M k i i := by rw [hdinv i, q_mul_one]
      have h1 := h8row.2.1 k i i
      rw [hsim_eq, q_pow_mul, hpow_nat k, ← hE_nsmul k μ] at h1; exact h1
    have htr : ∀ k, qMatTrace (qMatPow M k) ≤ QField.ofNat (n ^ (k + 1)) * E.eval (gNsmul k μ) := by
      intro k
      have h1 := h8row.2.2 k
      rw [h8sim.2 k, q_pow_mul, hpow_nat k, ← hE_nsmul k μ, ← q_mul_assoc, ← q_ofNat_mul,
          Nat.mul_comm n (n ^ k), ← Nat.pow_succ] at h1
      exact h1
    have hcyc : ∀ c st, walkEnd c st = c → walkWeight A c st = some (gNsmul st.length μ) →
        E.eval (gNsmul st.length μ) ≤ qMatPow M st.length c c ∧
        qMatPow M st.length c c ≤ qMatTrace (qMatPow M st.length) := by
      intro c st hend hwt
      have h8c := (thm08_diagonal_similarity_row_sum_and_cycle_lower_bound M).2.2 hMnn
      have h1 := h8c.1 c st; rw [hend, hwalk_hom, hwt] at h1
      have h2 : qMatPow M st.length c c ≤ qMatTrace (qMatPow M st.length) :=
        qMem_le_qSum_of_nonneg
          (fun y hy => by rcases List.mem_map.mp hy with ⟨r, _, rfl⟩; exact qMatPow_nonneg hMnn st.length r r)
          (List.mem_map.mpr ⟨c, mem_finList c, rfl⟩)
      exact ⟨h1, h2⟩
    exact ⟨hdiag, htr, hcyc⟩

end QMatAlgebra

/-! ============================================================================
    PILLAR 3: PERTURBATION ENVELOPES, DIRECTIONAL ISOLATION THRESHOLDS, AND
    EXACT SINGLE-EDGE KLEENE THRESHOLDS INCLUDING SELF-LOOPS (Theorems 12-15)
============================================================================ -/

section PerturbationAndThresholds

/-- Helper: split a walk `st` at any edge `e ∈ walkEdges s st`. -/
private theorem walk_split_at_edge {n : Nat} (s : Fin n) (st : List (Fin n)) (e : Fin n × Fin n)
    (he : e ∈ walkEdges s st) :
    ∃ (p q : List (Fin n)), st = p ++ e.2 :: q ∧ walkEnd s p = e.1 := by
  induction st generalizing s with
  | nil => exact False.elim (List.not_mem_nil he)
  | cons v vs ih =>
      rcases List.mem_cons.mp he with h1 | htail
      · have hs : s = e.1 := (congrArg Prod.fst h1).symm
        have hv : v = e.2 := (congrArg Prod.snd h1).symm
        subst hv; exact ⟨[], vs, rfl, hs⟩
      · rcases ih v htail with ⟨p, q, hst, hp⟩
        exact ⟨v :: p, q, by simp [hst], hp⟩

/-- Theorem 12 (Universal 1-Lipschitz Walk/Cycle Perturbation Envelopes & Non-Critical Margin):
    Over ANY `LinOrdAddCommGroup G` and ANY `n : Nat`:
    (i) 1-Lipschitz walk-weight envelope: if `‖B - A‖_∞ ≤ η` on shared finite edges (`0 ≤ η`), then for
        EVERY walk `st` of length `L`, `wB - wA ≤ L • η` and `wA - wB ≤ L • η` (so every cycle mean
        shifts by at most `η`);
    (ii) Non-critical edge circulation margin: if `u` is a potential for `A` at ceiling `μ` and a closed
         walk `st` contains an edge `e0` with strict reduced-weight slack `w0 + u e0.2 - u e0.1 ≤ μ - γ`
         (`0 ≤ γ`), then `wt ≤ st.length • μ - γ`! -/
theorem thm12_perturbation_envelopes_and_lipschitz_stability {G : Type} [LinOrdAddCommGroup G]
    {n : Nat} (A B : TMat G n) :
    (∀ (η : G), gLe gZero η →
      (∀ a b wa wb, A a b = some wa → B a b = some wb →
        gLe (gSub wb wa) η ∧ gLe (gSub wa wb) η) →
      ∀ (i : Fin n) (st : List (Fin n)) (wA wB : G),
        walkWeight A i st = some wA → walkWeight B i st = some wB →
        gLe (gSub wB wA) (gNsmul st.length η) ∧ gLe (gSub wA wB) (gNsmul st.length η)) ∧
    (∀ (u : TVec G n) (μ γ : G),
      (∀ a b w, A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ) →
      ∀ (c : Fin n) (st : List (Fin n)) (wt : G) (e0 : Fin n × Fin n) (w0 : G),
        walkEnd c st = c → walkWeight A c st = some wt →
        e0 ∈ walkEdges c st → A e0.1 e0.2 = some w0 →
        gLe (gSub (gAdd w0 (u e0.2)) (u e0.1)) (gSub μ γ) →
        gLe wt (gSub (gNsmul st.length μ) γ)) := by
  constructor
  · intro η _ hlip i st
    induction st generalizing i with
    | nil =>
        intro wA wB hA hB
        have h1 : wA = gZero := (Option.some.inj hA).symm
        have h2 : wB = gZero := (Option.some.inj hB).symm
        subst h1; subst h2
        simp only [List.length_nil, gNsmul_zero, gSub_self]
        exact ⟨gLe_refl _, gLe_refl _⟩
    | cons v vs ih =>
        intro wA wB hA hB
        simp only [walkWeight] at hA hB
        cases ha1 : A i v with
        | none => rw [ha1] at hA; cases hA
        | some a1 =>
            cases ha2 : walkWeight A v vs with
            | none => rw [ha1, ha2] at hA; simp [tMul] at hA
            | some a2 =>
                cases hb1 : B i v with
                | none => rw [hb1] at hB; cases hB
                | some b1 =>
                    cases hb2 : walkWeight B v vs with
                    | none => rw [hb1, hb2] at hB; simp [tMul] at hB
                    | some b2 =>
                        rw [ha1, ha2] at hA; rw [hb1, hb2] at hB
                        have hwA : gAdd a1 a2 = wA := Option.some.inj hA
                        have hwB : gAdd b1 b2 = wB := Option.some.inj hB
                        subst hwA; subst hwB
                        have hstep := hlip i v a1 b1 ha1 hb1
                        have htail := ih v a2 b2 ha2 hb2
                        simp only [List.length_cons, gNsmul_succ]
                        have hsub_add : ∀ x1 x2 y1 y2 : G,
                            gSub (gAdd x1 x2) (gAdd y1 y2) = gAdd (gSub x1 y1) (gSub x2 y2) := by
                          intro x1 x2 y1 y2; unfold gSub; rw [gNeg_add]; ac_rfl
                        rw [hsub_add b1 b2 a1 a2, hsub_add a1 a2 b1 b2]
                        exact ⟨gAdd_le_add hstep.1 htail.1, gAdd_le_add hstep.2 htail.2⟩
  · intro u μ γ hpot c st wt e0 w0 hend hwt hmem he0 hslack
    have h2 := thm02_walk_telescoping_and_critical_edge_potential A u μ hpot
    rcases walk_split_at_edge c st e0 hmem with ⟨p, q, hst, hpend⟩
    rw [hst] at hend hwt
    have hlen : st.length = p.length + (1 + q.length) := by rw [hst, List.length_append, List.length_cons]; omega
    rw [walkEnd_append, hpend] at hend; simp only [walkEnd] at hend
    rw [walkWeight_append, hpend] at hwt; simp only [walkWeight, he0] at hwt
    cases hp : walkWeight A c p with
    | none => rw [hp] at hwt; cases hwt
    | some wp =>
        cases hq : walkWeight A e0.2 q with
        | none => rw [hp, hq] at hwt; simp [tMul] at hwt
        | some wq =>
            rw [hp, hq] at hwt
            have hsum_eq : gAdd wp (gAdd w0 wq) = wt := Option.some.inj hwt
            have hbp := h2.1 c p wp hp; rw [hpend] at hbp
            have hbq := h2.1 e0.2 q wq hq; rw [hend] at hbq
            have htot := gAdd_le_add hbp (gAdd_le_add hslack hbq)
            have htel1 : gAdd (gSub (gAdd wp (u e0.1)) (u c))
                              (gAdd (gSub (gAdd w0 (u e0.2)) (u e0.1)) (gSub (gAdd wq (u c)) (u e0.2))) =
                         gAdd wp (gAdd w0 wq) := by
              rw [gSub_tel w0 wq (u e0.1) (u e0.2) (u c), gSub_tel wp (gAdd w0 wq) (u c) (u e0.1) (u c),
                  gSub_add_cancel]
            have hrhs : gAdd (gNsmul p.length μ) (gAdd (gSub μ γ) (gNsmul q.length μ)) =
                        gSub (gNsmul st.length μ) γ := by
              rw [hlen, gNsmul_add, gNsmul_add, gNsmul_succ, gNsmul_zero, gAdd_zero]
              unfold gSub; ac_rfl
            rw [htel1, hsum_eq, hrhs] at htot
            exact htot

/-- Perturbed matrix `A + eps * Δ` over `QField` (same support). -/
def tMatPerturb {n : Nat} (A Δ : TMat QField n) (eps : QField) : TMat QField n :=
  fun i j => match A i j, Δ i j with
    | some a, some d => some (a + eps * d)
    | _, _ => none

/-- Theorem 13 (Exact Directional-Perturbation Non-Critical Isolation Threshold over `QField` —
    Resolving v1 Thm 4.1(a) Division-Free with Explicit Separation Margin):
    Let `A, Δ : TMat QField n`, `‖Δ‖_∞ ≤ D` (`0 ≤ D`), `0 ≤ eps`, and `eps * (2*D + 1) ≤ η`:
    (i) Exact linear walk-weight decomposition `walkWeight (A + eps*Δ) i st = some (wA + eps * wD)`;
    (ii) Exact `‖Δ‖_∞` walk bound `-L*D ≤ wD ≤ L*D`;
    (iii) Strict non-critical isolation with explicit positive gap `L_c * L_nc * eps`:
          for EVERY non-critical closed walk (`wA_nc ≤ L_nc * μ - L_nc * η`) and EVERY critical closed
          walk (`wA_c = L_c * μ`),
          `L_c * (wA_nc + eps * wD_nc) + (L_c * L_nc) * eps ≤ L_nc * (wA_c + eps * wD_c)`!
          Hence for every `0 < eps` with `eps * (2*D + 1) ≤ η`, EVERY non-critical cycle is STRICTLY
          suboptimal in `A + eps * Δ`, forcing the perturbed maximum cycle mean onto `G^c(A)`! -/
theorem thm13_directional_perturbation_noncritical_isolation_threshold {n : Nat}
    (A Δ : TMat QField n) :
    (∀ (eps : QField) (i : Fin n) (st : List (Fin n)) (wA wD : QField),
      walkWeight A i st = some wA → walkWeight Δ i st = some wD →
      walkWeight (tMatPerturb A Δ eps) i st = some (wA + eps * wD)) ∧
    (∀ (D : QField), (0 : QField) ≤ D →
      (∀ a b d, Δ a b = some d → (-D) ≤ d ∧ d ≤ D) →
      ∀ (i : Fin n) (st : List (Fin n)) (wD : QField),
        walkWeight Δ i st = some wD →
        -(QField.ofNat st.length * D) ≤ wD ∧ wD ≤ QField.ofNat st.length * D) ∧
    (∀ (μ η D eps : QField) (c1 c2 : Fin n) (st_c st_nc : List (Fin n))
      (wAc wDc wAnc wDnc : QField),
      (0 : QField) ≤ D → (0 : QField) ≤ eps →
      (∀ a b d, Δ a b = some d → (-D) ≤ d ∧ d ≤ D) →
      eps * (QField.ofNat 2 * D + 1) ≤ η →
      walkWeight A c1 st_c = some wAc → walkWeight Δ c1 st_c = some wDc →
      walkWeight A c2 st_nc = some wAnc → walkWeight Δ c2 st_nc = some wDnc →
      wAc = QField.ofNat st_c.length * μ →
      wAnc ≤ QField.ofNat st_nc.length * μ + -(QField.ofNat st_nc.length * η) →
      ∃ (wPc wPnc : QField),
        walkWeight (tMatPerturb A Δ eps) c1 st_c = some wPc ∧
        walkWeight (tMatPerturb A Δ eps) c2 st_nc = some wPnc ∧
        QField.ofNat st_c.length * wPnc + QField.ofNat (st_c.length * st_nc.length) * eps ≤
        QField.ofNat st_nc.length * wPc) := by
  have hlin : ∀ (eps : QField) (i : Fin n) (st : List (Fin n)) (wA wD : QField),
      walkWeight A i st = some wA → walkWeight Δ i st = some wD →
      walkWeight (tMatPerturb A Δ eps) i st = some (wA + eps * wD) := by
    intro eps i st
    induction st generalizing i with
    | nil =>
        intro wA wD hA hD
        have h1 : wA = 0 := (Option.some.inj hA).symm
        have h2 : wD = 0 := (Option.some.inj hD).symm
        subst h1; subst h2
        simp only [walkWeight, q_mul_zero, q_add_zero]; rfl
    | cons v vs ih =>
        intro wA wD hA hD
        simp only [walkWeight] at hA hD
        cases ha1 : A i v with
        | none => rw [ha1] at hA; cases hA
        | some a1 =>
            cases ha2 : walkWeight A v vs with
            | none => rw [ha1, ha2] at hA; simp [tMul] at hA
            | some a2 =>
                cases hd1 : Δ i v with
                | none => rw [hd1] at hD; cases hD
                | some d1 =>
                    cases hd2 : walkWeight Δ v vs with
                    | none => rw [hd1, hd2] at hD; simp [tMul] at hD
                    | some d2 =>
                        rw [ha1, ha2] at hA; rw [hd1, hd2] at hD
                        have hwA : a1 + a2 = wA := Option.some.inj hA
                        have hwD : d1 + d2 = wD := Option.some.inj hD
                        subst hwA; subst hwD
                        simp only [walkWeight, tMatPerturb, ha1, hd1, ih v a2 d2 ha2 hd2]
                        change some ((a1 + eps * d1) + (a2 + eps * d2)) = some ((a1 + a2) + eps * (d1 + d2))
                        congr 1; rw [q_mul_add]; ac_rfl
  have hDbnd : ∀ (D : QField), (0 : QField) ≤ D →
      (∀ a b d, Δ a b = some d → (-D) ≤ d ∧ d ≤ D) →
      ∀ (i : Fin n) (st : List (Fin n)) (wD : QField),
        walkWeight Δ i st = some wD →
        -(QField.ofNat st.length * D) ≤ wD ∧ wD ≤ QField.ofNat st.length * D := by
    intro D _ hD i st
    induction st generalizing i with
    | nil =>
        intro wD hwD
        have h0 : wD = 0 := (Option.some.inj hwD).symm; subst h0
        simp only [List.length_nil, q_ofNat_zero, q_zero_mul]
        have hneg0 : -(0 : QField) = 0 := gNeg_zero (G := QField)
        rw [hneg0]; exact ⟨q_le_refl 0, q_le_refl 0⟩
    | cons v vs ih =>
        intro wD hwD
        simp only [walkWeight] at hwD
        cases hd1 : Δ i v with
        | none => rw [hd1] at hwD; cases hwD
        | some d1 =>
            cases hd2 : walkWeight Δ v vs with
            | none => rw [hd1, hd2] at hwD; simp [tMul] at hwD
            | some d2 =>
                rw [hd1, hd2] at hwD
                have hw : d1 + d2 = wD := Option.some.inj hwD; subst hw
                have h1 := hD i v d1 hd1
                have h2 := ih v d2 hd2
                have hlen : QField.ofNat (vs.length + 1) * D = D + QField.ofNat vs.length * D := by
                  rw [q_ofNat_add, q_add_mul, q_ofNat_one, q_one_mul, q_add_comm]
                simp only [List.length_cons, hlen]
                have hneg_add : -(D + QField.ofNat vs.length * D) = (-D) + -(QField.ofNat vs.length * D) :=
                  gNeg_add (G := QField) D (QField.ofNat vs.length * D)
                rw [hneg_add]
                exact ⟨q_add_le_add h1.1 h2.1, q_add_le_add h1.2 h2.2⟩
  refine ⟨hlin, hDbnd, ?_⟩
  · intro μ η D eps c1 c2 st_c st_nc wAc wDc wAnc wDnc hDnn heps hDall hthresh hAc hDc hAnc hDnc hc hnc
    refine ⟨wAc + eps * wDc, wAnc + eps * wDnc, hlin eps c1 st_c wAc wDc hAc hDc,
            hlin eps c2 st_nc wAnc wDnc hAnc hDnc, ?_⟩
    have hDnc_ub := (hDbnd D hDnn hDall c2 st_nc wDnc hDnc).2
    have hDc_lb := (hDbnd D hDnn hDall c1 st_c wDc hDc).1
    let Lc := st_c.length
    let Lnc := st_nc.length
    have hLc : (0 : QField) ≤ QField.ofNat Lc := q_ofNat_nonneg Lc
    have hLnc : (0 : QField) ≤ QField.ofNat Lnc := q_ofNat_nonneg Lnc
    have hProd : (0 : QField) ≤ QField.ofNat (Lc * Lnc) := q_ofNat_nonneg (Lc * Lnc)
    have h1 : wAnc + eps * wDnc ≤ (QField.ofNat Lnc * μ + -(QField.ofNat Lnc * η)) + eps * (QField.ofNat Lnc * D) :=
      q_add_le_add hnc (q_mul_le_mul_of_nonneg_left hDnc_ub heps)
    have hLHS := q_mul_le_mul_of_nonneg_left h1 hLc
    have h2 : QField.ofNat Lc * μ + eps * (-(QField.ofNat Lc * D)) ≤ wAc + eps * wDc := by
      rw [hc]; exact q_add_le_add (q_le_refl _) (q_mul_le_mul_of_nonneg_left hDc_lb heps)
    have hRHS := q_mul_le_mul_of_nonneg_left h2 hLnc
    -- Show gap inequality using `eps * (2*D + 1) ≤ η`
    have hneg_mul : ∀ x y : QField, x * (-y) = -(x * y) := by
      intro x y
      apply gAdd_cancel_left (G := QField) (c := x * y)
      change x * y + x * (-y) = x * y + -(x * y)
      rw [← q_mul_add, q_add_right_neg, q_mul_zero, q_add_right_neg]
    have h2D : QField.ofNat 2 * D = D + D := by
      have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
      rw [h2eq, q_add_mul, q_one_mul]
    have hth' : eps * D + eps * D + eps ≤ η := by
      rw [h2D, q_mul_add, q_mul_add, q_mul_one] at hthresh; exact hthresh
    have hmid_step := q_mul_le_mul_of_nonneg_left hth' hProd
    -- Add `-(QField.ofNat (Lc * Lnc) * η) + QField.ofNat (Lc * Lnc) * (μ + -(eps * D))` to rearrange cleanly
    have hmid :
        QField.ofNat Lc * ((QField.ofNat Lnc * μ + -(QField.ofNat Lnc * η)) + eps * (QField.ofNat Lnc * D)) +
        QField.ofNat (Lc * Lnc) * eps ≤
        QField.ofNat Lnc * (QField.ofNat Lc * μ + eps * (-(QField.ofNat Lc * D))) := by
      let P := QField.ofNat (Lc * Lnc)
      have hP : P = QField.ofNat Lc * QField.ofNat Lnc := q_ofNat_mul Lc Lnc
      have hL_eq : QField.ofNat Lc * ((QField.ofNat Lnc * μ + -(QField.ofNat Lnc * η)) + eps * (QField.ofNat Lnc * D)) +
                   P * eps =
                   P * μ + -(P * η) + P * (eps * D + eps) := by
        rw [q_mul_add, q_mul_add, hneg_mul, q_mul_add, hP]; ac_rfl
      have hR_eq : QField.ofNat Lnc * (QField.ofNat Lc * μ + eps * (-(QField.ofNat Lc * D))) =
                   P * μ + -(P * (eps * D)) := by
        rw [q_mul_add, hneg_mul, hneg_mul, hP]; ac_rfl
      rw [hL_eq, hR_eq]
      -- Need: `P * μ + -(P * η) + P * (eps * D + eps) ≤ P * μ + -(P * (eps * D))`
      -- Equivalent to `P * (eps * D + eps * D + eps) ≤ P * η`!
      have hdiff : (0 : QField) ≤ gSub (P * η) (P * (eps * D + eps * D + eps)) :=
        (gSub_nonneg (G := QField)).mpr hmid_step
      have hfin := q_add_le_add (q_le_refl (P * μ + -(P * η) + P * (eps * D + eps))) hdiff
      rw [q_add_zero] at hfin
      have hsimp : (P * μ + -(P * η) + P * (eps * D + eps)) +
                   gSub (P * η) (P * (eps * D + eps * D + eps)) =
                   P * μ + -(P * (eps * D)) := by
        change (P * μ + -(P * η) + P * (eps * D + eps)) + (P * η + -(P * (eps * D + eps * D + eps))) = _
        have hexp : P * (eps * D + eps * D + eps) = P * (eps * D + eps) + P * (eps * D) := by
          rw [q_mul_add, q_mul_add, q_mul_add]; ac_rfl
        have hna : -(P * (eps * D + eps) + P * (eps * D)) = -(P * (eps * D + eps)) + -(P * (eps * D)) :=
          gNeg_add (G := QField) _ _
        rw [hexp, hna]
        calc (P * μ + -(P * η) + P * (eps * D + eps)) + (P * η + (-(P * (eps * D + eps)) + -(P * (eps * D))))
            = (P * μ + -(P * (eps * D))) + ((-(P * η) + P * η) + (P * (eps * D + eps) + -(P * (eps * D + eps)))) := by ac_rfl
          _ = P * μ + -(P * (eps * D)) := by rw [q_add_left_neg, q_add_right_neg, q_zero_add, q_add_zero]
      rw [hsimp] at hfin; exact hfin
    exact q_le_trans (q_add_le_add hLHS (q_le_refl _)) (q_le_trans hmid hRHS)

/-- Single-edge update of a tropical matrix `Abar` at `(u, v)` to weight `some w_new`. -/
def tMatUpd {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (Abar : TMat G n) (u v : Fin n) (w_new : G) : TMat G n :=
  fun i j => if i = u ∧ j = v then some w_new else Abar i j

/-- Count occurrences of directed edge `(u, v)` in an edge list. -/
private def countEdge {n : Nat} (u v : Fin n) : List (Fin n × Fin n) → Nat
  | [] => 0
  | e :: es => (if e = (u, v) then 1 else 0) + countEdge u v es

private theorem countEdge_append {n : Nat} (u v : Fin n) (l1 l2 : List (Fin n × Fin n)) :
    countEdge u v (l1 ++ l2) = countEdge u v l1 + countEdge u v l2 := by
  induction l1 with
  | nil => simp [countEdge]
  | cons a as ih => simp [countEdge, ih, Nat.add_assoc]

private theorem walkWeight_upd_eq_of_count_zero {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (Abar : TMat G n) (u v : Fin n) (w_new : G) (s : Fin n) (st : List (Fin n))
    (hc : countEdge u v (walkEdges s st) = 0) :
    walkWeight (tMatUpd Abar u v w_new) s st = walkWeight Abar s st := by
  induction st generalizing s with
  | nil => rfl
  | cons a as ih =>
      simp only [walkEdges, countEdge] at hc
      have hne : (s, a) ≠ (u, v) := by
        intro heq; rw [heq] at hc; simp at hc
      have htail : countEdge u v (walkEdges a as) = 0 := by
        have h0 : (if (s, a) = (u, v) then 1 else 0) = 0 := by simp [hne]
        omega
      have hnot : ¬(s = u ∧ a = v) := fun ⟨h1, h2⟩ => hne (by rw [h1, h2])
      simp only [walkWeight, tMatUpd, hnot, ite_false, ih a htail]

private theorem walk_split_first_edge {n : Nat} (u v : Fin n) (s : Fin n) (st : List (Fin n))
    (hpos : 1 ≤ countEdge u v (walkEdges s st)) :
    ∃ (p q : List (Fin n)),
      st = p ++ v :: q ∧ walkEnd s p = u ∧
      countEdge u v (walkEdges s p) = 0 ∧
      countEdge u v (walkEdges v q) + 1 = countEdge u v (walkEdges s st) := by
  induction st generalizing s with
  | nil => simp [walkEdges, countEdge] at hpos
  | cons a as ih =>
      simp only [walkEdges, countEdge] at hpos ⊢
      by_cases heq : (s, a) = (u, v)
      · have hs : s = u := congrArg Prod.fst heq
        have ha : a = v := congrArg Prod.snd heq
        subst hs; subst ha
        refine ⟨[], as, rfl, rfl, rfl, ?_⟩
        simp [Nat.add_comm]
      · have h0 : (if (s, a) = (u, v) then 1 else 0) = 0 := by simp [heq]
        rw [h0, Nat.zero_add] at hpos ⊢
        rcases ih a hpos with ⟨p, q, hst, hpend, hpc, hqc⟩
        refine ⟨a :: p, q, by simp [hst], hpend, ?_, hqc⟩
        simp [walkEdges, countEdge, heq, hpc]

private theorem walkWeight_mono {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    {A B : TMat G n} (hAB : tMatLe A B) (s : Fin n) (st : List (Fin n)) :
    tLe (walkWeight A s st) (walkWeight B s st) := by
  induction st generalizing s with
  | nil => exact tLe_refl _
  | cons v vs ih => exact tMul_le_mul (hAB s v) (ih v)

/-- Theorem 14 (Exact Single-Edge Kleene Threshold, Sub-Threshold Plateau Invariance, Super-Threshold
    Positive Cycle, and Self-Loop Special Case `u = v` — Completely Resolving v1 Thm 4.1(b)):
    Over ANY `LinOrdAddCommGroup G` (`n ≥ 1`), let `Abar` have no positive closed walks and finite
    Kleene star `K i j` (`kleeneStar Abar i j = some (K i j)`). For ANY ordered pair `(u, v)`
    (EXPLICITLY including self-loops `u = v`!), let `wStar := gNeg (K v u)`:
    (i) Plateau invariance: if `w_new ≤ wStar`, then `tMatUpd Abar u v w_new` STILL has NO positive
        closed walks (`∀ c st wt, closed → wt ≤ 0`);
    (ii) Exact threshold criticality: if `w_new = wStar`, there EXISTS a closed walk through `(u, v)`
         of length `1 ≤ L ≤ n` with exact weight `0` (`walkWeight = tOne`);
    (iii) Strict super-threshold jump: if `wStar ≤ w_new`, there EXISTS a closed walk through `(u, v)`
          of length `1 ≤ L ≤ n` with finite weight `wt ≥ w_new - wStar` (strictly positive whenever
          `w_new ≠ wStar`, i.e., `¬ w_new ≤ wStar`!);
    (iv) Self-loop identity (`u = v`): `wStar = 0`, so the additive threshold is `δ*_{uu} = -Abar_{uu}`! -/
theorem thm14_single_edge_kleene_threshold_and_plateau_invariance
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (Abar : TMat G n)
    (hnpc : ∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero)
    (K : Fin n → Fin n → G) (hK : ∀ i j, kleeneStar Abar i j = some (K i j))
    (u v : Fin n) :
    let wStar : G := gNeg (K v u)
    (∀ w_new : G, gLe w_new wStar →
      ∀ c st wt, walkEnd c st = c → walkWeight (tMatUpd Abar u v w_new) c st = some wt → gLe wt gZero) ∧
    (∃ st : List (Fin n),
      1 ≤ st.length ∧ st.length ≤ n ∧ walkEnd u st = u ∧
      (u, v) ∈ walkEdges u st ∧ walkWeight (tMatUpd Abar u v wStar) u st = tOne) ∧
    (∀ w_new : G, gLe wStar w_new →
      ∃ (st : List (Fin n)) (wt : G),
        1 ≤ st.length ∧ st.length ≤ n ∧ walkEnd u st = u ∧
        (u, v) ∈ walkEdges u st ∧ walkWeight (tMatUpd Abar u v w_new) u st = some wt ∧
        gLe (gSub w_new wStar) wt) ∧
    (u = v → wStar = gZero ∧ ∀ a_uu : G, gSub wStar a_uu = gNeg a_uu) := by
  have h4 := thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector hn Abar hnpc
  have hdiagK : ∀ i, K i i = gZero := fun i => by
    have h1 := h4.2.1 i; rw [hK i i] at h1; exact Option.some.inj h1
  have hsubK : ∀ i j k, gLe (gAdd (K i j) (K j k)) (K i k) := fun i j k => by
    have h1 := h4.2.2.1 i j k; rw [hK i j, hK j k, hK i k] at h1; exact h1
  have hwalk_le_K : ∀ i st wt, walkWeight Abar i st = some wt → gLe wt (K i (walkEnd i st)) := by
    intro i st wt hwt
    have h1 := tLe_trans (walkWeight_le_tMatPow Abar i st) (h4.1 st.length i (walkEnd i st))
    rw [hwt, hK i (walkEnd i st)] at h1; exact h1
  have hstar_walk : ∀ i j : Fin n, ∃ st : List (Fin n),
      st.length < n ∧ walkEnd i st = j ∧ walkWeight Abar i st = some (K i j) := by
    intro i j
    have h1 := hK i j; unfold kleeneStar at h1
    rcases List.mem_map.mp (tSum_eq_some_exists h1) with ⟨k, hk, hpow⟩
    rcases tMatPow_eq_some_exists_walk Abar k i j (K i j) hpow with ⟨st, hlen, hend, hwt⟩
    exact ⟨st, by rw [hlen]; exact List.mem_range.mp hk, hend, hwt⟩
  have hA_le_wStar : tLe (Abar u v) (some (gNeg (K v u))) := by
    cases ha : Abar u v with
    | none => exact tBot_le _
    | some a_uv =>
        have h1 : gLe a_uv (K u v) := by
          have hw : walkWeight Abar u [v] = some a_uv := by simp [walkWeight, ha, tMul_one]
          have h := hwalk_le_K u [v] a_uv hw; exact h
        have h2 : gLe (gAdd a_uv (K v u)) gZero := by
          have h := gLe_trans (gAdd_le_add h1 (gLe_refl (K v u))) (hsubK u v u)
          rw [hdiagK u] at h; exact h
        have h3 := gAdd_le_add_right h2 (gNeg (K v u))
        rw [gAdd_assoc, gAdd_right_neg, gAdd_zero, gZero_add] at h3
        exact h3
  -- Part (i): Plateau invariance via induction on `m = countEdge u v (walkEdges a st)`
  have hplateau : ∀ w_new : G, gLe w_new (gNeg (K v u)) →
      ∀ c st wt, walkEnd c st = c → walkWeight (tMatUpd Abar u v w_new) c st = some wt → gLe wt gZero := by
    intro w_new hle_star
    have hopen : ∀ (m : Nat) (a : Fin n) (st : List (Fin n)) (wt : G),
        countEdge u v (walkEdges a st) = m →
        walkWeight (tMatUpd Abar u v w_new) a st = some wt →
        (m = 0 → gLe wt (K a (walkEnd a st))) ∧
        (1 ≤ m → gLe wt (gAdd (K a u) (gAdd w_new (K v (walkEnd a st))))) := by
      intro m; induction m with
      | zero =>
          intro a st wt hc hwt
          refine ⟨fun _ => ?_, fun h1 => by omega⟩
          rw [walkWeight_upd_eq_of_count_zero Abar u v w_new a st hc] at hwt
          exact hwalk_le_K a st wt hwt
      | succ m ih =>
          intro a st wt hc hwt
          refine ⟨fun h0 => by omega, fun _ => ?_⟩
          rcases walk_split_first_edge u v a st (by omega) with ⟨p, q, hst, hpend, hpc, hqc⟩
          have hqm : countEdge u v (walkEdges v q) = m := by omega
          rw [hst] at hwt
          have hend_eq : walkEnd a st = walkEnd v q := by
            rw [hst, walkEnd_append, hpend]; rfl
          rw [walkWeight_append, hpend] at hwt
          simp only [walkWeight, tMatUpd] at hwt
          cases hp : walkWeight (tMatUpd Abar u v w_new) a p with
          | none => rw [hp] at hwt; cases hwt
          | some wp =>
              cases hq : walkWeight (tMatUpd Abar u v w_new) v q with
              | none => rw [hp, hq] at hwt; simp [tMul] at hwt
              | some wq =>
                  rw [hp, hq] at hwt
                  have hsum : gAdd wp (gAdd w_new wq) = wt := Option.some.inj hwt
                  rw [walkWeight_upd_eq_of_count_zero Abar u v w_new a p hpc] at hp
                  have hbp : gLe wp (K a u) := by rw [← hpend]; exact hwalk_le_K a p wp hp
                  have hbq : gLe wq (K v (walkEnd v q)) := by
                    have hih := ih v q wq hqm hq
                    cases m with
                    | zero => exact hih.1 rfl
                    | succ m' =>
                        have h1 := hih.2 (by omega)
                        have h2 : gLe (gAdd (K v u) w_new) gZero := by
                          have h := gAdd_le_add_left hle_star (K v u)
                          rw [gAdd_right_neg] at h; exact h
                        have h3 : gLe (gAdd (K v u) (gAdd w_new (K v (walkEnd v q)))) (K v (walkEnd v q)) := by
                          rw [← gAdd_assoc]
                          have h := gAdd_le_add_right h2 (K v (walkEnd v q))
                          rw [gZero_add] at h; exact h
                        exact gLe_trans h1 h3
                  rw [← hsum, hend_eq]
                  exact gAdd_le_add hbp (gAdd_le_add (gLe_refl w_new) hbq)
    intro c st wt hend hwt
    cases hm : countEdge u v (walkEdges c st) with
    | zero =>
        have h1 := (hopen 0 c st wt hm hwt).1 rfl
        rw [hend, hdiagK c] at h1; exact h1
    | succ m =>
        have h1 := (hopen (m + 1) c st wt hm hwt).2 (by omega)
        rw [hend] at h1
        have hrearr : gAdd (K c u) (gAdd w_new (K v c)) = gAdd w_new (gAdd (K v c) (K c u)) := by ac_rfl
        rw [hrearr] at h1
        have h2 : gLe (gAdd w_new (gAdd (K v c) (K c u))) (gAdd (gNeg (K v u)) (K v u)) :=
          gAdd_le_add hle_star (hsubK v c u)
        rw [gAdd_left_neg] at h2
        exact gLe_trans h1 h2
  -- Part (iii): Super-threshold walk construction (also gives Part (ii) immediately!)
  have hsuper : ∀ w_new : G, gLe (gNeg (K v u)) w_new →
      ∃ (st : List (Fin n)) (wt : G),
        1 ≤ st.length ∧ st.length ≤ n ∧ walkEnd u st = u ∧
        (u, v) ∈ walkEdges u st ∧ walkWeight (tMatUpd Abar u v w_new) u st = some wt ∧
        gLe (gSub w_new (gNeg (K v u))) wt := by
    intro w_new hge
    have hmono : tMatLe Abar (tMatUpd Abar u v w_new) := by
      intro a b; unfold tMatUpd
      by_cases hab : a = u ∧ b = v
      · rcases hab with ⟨rfl, rfl⟩; simp only
        exact tLe_trans hA_le_wStar hge
      · simp only [hab, ite_false]; exact tLe_refl _
    rcases hstar_walk v u with ⟨q, hqlen, hqend, hqwt⟩
    have hq_upd : tLe (some (K v u)) (walkWeight (tMatUpd Abar u v w_new) v q) := by
      rw [← hqwt]; exact walkWeight_mono hmono v q
    cases hqw : walkWeight (tMatUpd Abar u v w_new) v q with
    | none => rw [hqw] at hq_upd; exact False.elim hq_upd
    | some wq =>
        rw [hqw] at hq_upd
        refine ⟨v :: q, gAdd w_new wq, by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
        · exact hqend
        · exact List.mem_cons_self ..
        · simp only [walkWeight, tMatUpd, hqw]; rfl
        · have heq : gSub w_new (gNeg (K v u)) = gAdd w_new (K v u) := by unfold gSub; rw [gNeg_neg]
          rw [heq]; exact gAdd_le_add (gLe_refl w_new) hq_upd
  dsimp only
  refine ⟨hplateau, ?_, hsuper, ?_⟩
  · rcases hsuper (gNeg (K v u)) (gLe_refl _) with ⟨st, wt, h1, h2, hend, hmem, hwt, hge⟩
    rw [gSub_self] at hge
    have hle := hplateau (gNeg (K v u)) (gLe_refl _) u st wt hend hwt
    have hwt0 : wt = gZero := gLe_antisymm hle hge
    rw [hwt0] at hwt
    exact ⟨st, h1, h2, hend, hmem, hwt⟩
  · intro huv; subst huv
    rw [hdiagK u, gNeg_zero]
    refine ⟨rfl, fun a_uu => ?_⟩
    unfold gSub; exact gZero_add (gNeg a_uu)

/-- Theorem 15 (Critical-Edge Zero-Threshold Characterization & Strict Positivity for Non-Critical Edges):
    Under the hypotheses of `thm14` with potential `u_pot` (`Abar a b = some w → w + u_pot b - u_pot a ≤ 0`),
    for EVERY finite edge `Abar a b = some w`, let `δ* := gSub (gNeg (K b a)) w = -(w + K b a)`:
    (i) Nonnegativity: `0 ≤ δ*` ALWAYS;
    (ii) Exact biconditional: `δ* = 0 ↔ isCritEdge Abar a b`! -/
theorem thm15_critical_edge_zero_threshold_and_noncritical_strict_positivity
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (hn : 0 < n) (Abar : TMat G n)
    (hnpc : ∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero)
    (K : Fin n → Fin n → G) (hK : ∀ i j, kleeneStar Abar i j = some (K i j))
    (a b : Fin n) (w : G) (hab : Abar a b = some w) :
    let δstar : G := gSub (gNeg (K b a)) w
    gLe gZero δstar ∧ (δstar = gZero ↔ isCritEdge Abar a b) := by
  have h4 := thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector hn Abar hnpc
  have hdiagK : ∀ i, K i i = gZero := fun i => by
    have h1 := h4.2.1 i; rw [hK i i] at h1; exact Option.some.inj h1
  have hsubK : ∀ i j k, gLe (gAdd (K i j) (K j k)) (K i k) := fun i j k => by
    have h1 := h4.2.2.1 i j k; rw [hK i j, hK j k, hK i k] at h1; exact h1
  have hwalk_le_K : ∀ i st wt, walkWeight Abar i st = some wt → gLe wt (K i (walkEnd i st)) := by
    intro i st wt hwt
    have h1 := tLe_trans (walkWeight_le_tMatPow Abar i st) (h4.1 st.length i (walkEnd i st))
    rw [hwt, hK i (walkEnd i st)] at h1; exact h1
  have hstar_walk : ∀ i j : Fin n, ∃ st : List (Fin n),
      st.length < n ∧ walkEnd i st = j ∧ walkWeight Abar i st = some (K i j) := by
    intro i j
    have h1 := hK i j; unfold kleeneStar at h1
    rcases List.mem_map.mp (tSum_eq_some_exists h1) with ⟨k, hk, hpow⟩
    rcases tMatPow_eq_some_exists_walk Abar k i j (K i j) hpow with ⟨st, hlen, hend, hwt⟩
    exact ⟨st, by rw [hlen]; exact List.mem_range.mp hk, hend, hwt⟩
  have hsum_nonpos : gLe (gAdd w (K b a)) gZero := by
    have hw : gLe w (K a b) := hwalk_le_K a [b] w (by simp [walkWeight, hab, tMul_one])
    have h1 := gLe_trans (gAdd_le_add hw (gLe_refl (K b a))) (hsubK a b a)
    rw [hdiagK a] at h1; exact h1
  have hδ_eq : gSub (gNeg (K b a)) w = gNeg (gAdd w (K b a)) := by
    unfold gSub; rw [gNeg_add]; ac_rfl
  dsimp only; rw [hδ_eq]
  refine ⟨?_, ?_⟩
  · have h := gNeg_le_neg hsum_nonpos; rw [gNeg_zero] at h; exact h
  · constructor
    · intro h0
      have hsum0 : gAdd w (K b a) = gZero := by
        have h := congrArg gNeg h0; rw [gNeg_neg, gNeg_zero] at h; exact h
      rcases hstar_walk b a with ⟨q, _, hqend, hqwt⟩
      refine ⟨a, b :: q, hqend, ?_, List.mem_cons_self ..⟩
      simp only [walkWeight, hab, hqwt]; change some (gAdd w (K b a)) = some gZero; rw [hsum0]
    · rintro ⟨c, st, hend, hwt, hmem⟩
      rcases walk_split_at_edge c st (a, b) hmem with ⟨p, q, hst, hpend⟩
      rw [hst] at hend hwt
      rw [walkEnd_append, hpend] at hend; simp only [walkEnd] at hend
      rw [walkWeight_append, hpend] at hwt; simp only [walkWeight, hab] at hwt
      cases hp : walkWeight Abar c p with
      | none => rw [hp] at hwt; cases hwt
      | some wp =>
          cases hq : walkWeight Abar b q with
          | none => rw [hp, hq] at hwt; simp [tMul, tOne] at hwt
          | some wq =>
              rw [hp, hq] at hwt
              have hsum0 : gAdd wp (gAdd w wq) = gZero := Option.some.inj hwt
              have hle_qp : gLe (gAdd wq wp) (K b a) := by
                dsimp only at hpend
                have hbq : gLe wq (K b c) := by rw [← hend]; exact hwalk_le_K b q wq hq
                have hbp : gLe wp (K c a) := by rw [← hpend]; exact hwalk_le_K c p wp hp
                exact gLe_trans (gAdd_le_add hbq hbp) (hsubK b c a)
              have hge0 : gLe gZero (gAdd w (K b a)) := by
                have h1 := gAdd_le_add_left hle_qp w
                have h2 : gAdd w (gAdd wq wp) = gAdd wp (gAdd w wq) := by ac_rfl
                rw [h2, hsum0] at h1; exact h1
              have heq0 : gAdd w (K b a) = gZero := gLe_antisymm hsum_nonpos hge0
              rw [heq0, gNeg_zero]

end PerturbationAndThresholds

/-! ============================================================================
    PILLAR 4: ASSIGNMENT-CYCLE DUALITY, TROPICAL POWER-GROWTH ENVELOPES,
    HILBERT-KLEENE COLUMN IDENTITY & CONCRETE WITNESS ATLAS (Theorems 16-20)
============================================================================ -/

section AssignmentPowerAndWitnesses

/-- Finite list sum over any `LinOrdAddCommGroup G`. -/
def gListSum {G : Type} [LinOrdAddCommGroup G] : List G → G
  | [] => gZero
  | x :: xs => gAdd x (gListSum xs)

theorem gListSum_append {G : Type} [LinOrdAddCommGroup G] (l1 l2 : List G) :
    gListSum (l1 ++ l2) = gAdd (gListSum l1) (gListSum l2) := by
  induction l1 with
  | nil => simp [gListSum, gZero_add]
  | cons a as ih => simp only [List.cons_append, gListSum, ih, gAdd_assoc]

theorem gListSum_add {G : Type} [LinOrdAddCommGroup G] {α : Type} (l : List α) (f g : α → G) :
    gListSum (l.map fun x => gAdd (f x) (g x)) = gAdd (gListSum (l.map f)) (gListSum (l.map g)) := by
  induction l with
  | nil => simp [gListSum, gZero_add]
  | cons a as ih => simp only [List.map_cons, gListSum, ih]; ac_rfl

theorem gListSum_sub {G : Type} [LinOrdAddCommGroup G] {α : Type} (l : List α) (f g : α → G) :
    gListSum (l.map fun x => gSub (f x) (g x)) = gSub (gListSum (l.map f)) (gListSum (l.map g)) := by
  induction l with
  | nil => simp [gListSum, gSub_self]
  | cons a as ih =>
      simp only [List.map_cons, gListSum, ih]
      unfold gSub; rw [gNeg_add]; ac_rfl

theorem gListSum_const {G : Type} [LinOrdAddCommGroup G] {α : Type} (l : List α) (c : G) :
    gListSum (l.map fun _ => c) = gNsmul l.length c := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp only [List.map_cons, gListSum, List.length_cons, gNsmul_succ, ih]

theorem gListSum_le_sum {G : Type} [LinOrdAddCommGroup G] {α : Type} (l : List α) (f g : α → G)
    (h : ∀ x ∈ l, gLe (f x) (g x)) :
    gLe (gListSum (l.map f)) (gListSum (l.map g)) := by
  induction l with
  | nil => exact gLe_refl _
  | cons a as ih =>
      exact gAdd_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem gListSum_eq_of_le {G : Type} [LinOrdAddCommGroup G] {α : Type} (l : List α) (f g : α → G)
    (hle : ∀ x ∈ l, gLe (f x) (g x)) (heq : gListSum (l.map f) = gListSum (l.map g)) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
  | cons a as ih =>
      simp only [List.map_cons, gListSum] at heq
      have h1 := hle a (List.mem_cons_self ..)
      have h2 := gListSum_le_sum as f g (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      have ⟨hea, heas⟩ := gAdd_eq_add_of_le h1 h2 heq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hea
      · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) heas x htail

private theorem finList_pairwise_ne (n : Nat) : (finList n).Pairwise (· ≠ ·) := by
  unfold finList
  have hrange_pw : ∀ r : Nat, (List.range r).Pairwise (· ≠ ·) := by
    intro r; induction r with
    | zero => exact List.Pairwise.nil
    | succ r ihr =>
        rw [List.range_succ, List.pairwise_append]
        refine ⟨ihr, List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil, ?_⟩
        intro x hx y hy; have := List.mem_range.mp hx
        rcases List.mem_cons.mp hy with rfl | hnil
        · omega
        · exact False.elim (List.not_mem_nil hnil)
  have hpm : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n), l.Pairwise (· ≠ ·) →
      (l.pmap (fun k hk => (⟨k, hk⟩ : Fin n)) hl).Pairwise (· ≠ ·) := by
    intro l; induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons x xs ihp =>
        intro hl hpw; cases hpw with
        | cons hx hxs =>
            simp only [List.pmap]
            refine List.Pairwise.cons ?_ (ihp _ hxs)
            intro y hy heq
            rcases List.mem_pmap.mp hy with ⟨z, hz, rfl⟩
            exact hx z hz (congrArg Fin.val heq)
  exact hpm (List.range n) (fun _ h => List.mem_range.mp h) (hrange_pw n)

private theorem list_split_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ p q : List α, l = p ++ a :: q := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨[], xs, rfl⟩
      · rcases ih htail with ⟨p, q, rfl⟩
        exact ⟨x :: p, q, rfl⟩

theorem gListSum_eq_of_nodup_same_mem {G : Type} [LinOrdAddCommGroup G] {α : Type}
    (l1 l2 : List α) (h1 : l1.Pairwise (· ≠ ·)) (h2 : l2.Pairwise (· ≠ ·))
    (hsame : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → G) :
    gListSum (l1.map f) = gListSum (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ =>
          have hb := (hsame b).mpr (List.mem_cons_self ..)
          exact False.elim (List.not_mem_nil hb)
  | cons a as ih =>
      cases h1 with
      | cons ha has =>
          have ha2 : a ∈ l2 := (hsame a).mp (List.mem_cons_self ..)
          rcases list_split_mem ha2 with ⟨p, q, rfl⟩
          have hpq_pw : (p ++ q).Pairwise (· ≠ ·) := by
            rw [List.pairwise_append] at h2 ⊢
            rcases h2 with ⟨hp, haq, hcross⟩
            cases haq with
            | cons _ hq =>
                exact ⟨hp, hq, fun x hx y hy => hcross x hx y (List.mem_cons_of_mem _ hy)⟩
          have ha_not_pq : a ∉ p ++ q := by
            rw [List.pairwise_append] at h2
            rcases h2 with ⟨_, haq, hcross⟩
            cases haq with
            | cons haq' _ =>
                intro hm
                rcases List.mem_append.mp hm with hp | hq
                · exact hcross a hp a (List.mem_cons_self ..) rfl
                · exact haq' a hq rfl
          have hsame' : ∀ x, x ∈ as ↔ x ∈ p ++ q := by
            intro x; constructor
            · intro hx
              have hxa : x ≠ a := fun h => ha x hx h.symm
              have h2m := (hsame x).mp (List.mem_cons_of_mem _ hx)
              rcases List.mem_append.mp h2m with hp | hq
              · exact List.mem_append_left _ hp
              · rcases List.mem_cons.mp hq with rfl | hq'
                · exact False.elim (hxa rfl)
                · exact List.mem_append_right _ hq'
            · intro hx
              have hxa : x ≠ a := fun h => ha_not_pq (h ▸ hx)
              have h2m : x ∈ p ++ a :: q := by
                rcases List.mem_append.mp hx with hp | hq
                · exact List.mem_append_left _ hp
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
              rcases List.mem_cons.mp ((hsame x).mpr h2m) with rfl | htail
              · exact False.elim (hxa rfl)
              · exact htail
          have hih := ih (p ++ q) has hpq_pw hsame'
          simp only [List.map_cons, List.map_append, gListSum, gListSum_append] at hih ⊢
          rw [hih]; ac_rfl

theorem gListSum_perm_fin {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (σ σInv : Fin n → Fin n) (hL : ∀ i, σInv (σ i) = i) (hR : ∀ i, σ (σInv i) = i)
    (f : Fin n → G) :
    gListSum ((finList n).map fun i => f (σ i)) = gListSum ((finList n).map f) := by
  have hmap : ((finList n).map fun i => f (σ i)) = ((finList n).map σ).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply gListSum_eq_of_nodup_same_mem
  · -- `((finList n).map σ).Pairwise (· ≠ ·)`
    have hpw_map : ∀ (l : List (Fin n)), l.Pairwise (· ≠ ·) → (l.map σ).Pairwise (· ≠ ·) := by
      intro l hl; induction l with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
          cases hl with
          | cons ha has =>
              refine List.Pairwise.cons (fun y hy heq => ?_) (ih has)
              rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
              exact ha b hb (by have := congrArg σInv heq; rw [hL a, hL b] at this; exact this)
    exact hpw_map (finList n) (finList_pairwise_ne n)
  · exact finList_pairwise_ne n
  · intro x; constructor
    · intro _; exact mem_finList x
    · intro _; exact List.mem_map.mpr ⟨σInv x, mem_finList (σInv x), hR x⟩

/-- Theorem 16 (Universal Assignment-Cycle Upper Bound over ANY `LinOrdAddCommGroup G`):
    Given potential `u` and ceiling `μ` (`A a b = some w → w + u b - u a ≤ μ`), EVERY permutation
    `σ : Fin n → Fin n` (with inverse `σInv`) whose edges are finite (`A i (σ i) = some (w i)`)
    obeys `∑_i w i ≤ n • μ`! -/
theorem thm16_assignment_cycle_universal_upper_bound {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (u : TVec G n) (μ : G)
    (hpot : ∀ a b w, A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ)
    (σ σInv : Fin n → Fin n) (hL : ∀ i, σInv (σ i) = i) (hR : ∀ i, σ (σInv i) = i)
    (w : Fin n → G) (hw : ∀ i, A i (σ i) = some (w i)) :
    gLe (gListSum ((finList n).map w)) (gNsmul n μ) := by
  have h1 : gLe (gListSum ((finList n).map fun i => gSub (gAdd (w i) (u (σ i))) (u i)))
                (gListSum ((finList n).map fun _ => μ)) :=
    gListSum_le_sum (finList n) _ _ (fun i _ => hpot i (σ i) (w i) (hw i))
  rw [gListSum_sub, gListSum_add, gListSum_perm_fin σ σInv hL hR u, gSub_add_cancel,
      gListSum_const, finList_length] at h1
  exact h1

/-- Shifted matrix `Abar = A - μ`. -/
def shiftTMat {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) (μ : G) : TMat G n :=
  fun i j => match A i j with | some w => some (gSub w μ) | none => none

/-- Theorem 17 (Exact Assignment-Cycle Equality ↔ Critical Cycle Cover Biconditional):
    Under the hypotheses of `thm16`, letting `Abar := shiftTMat A μ`:
    `∑_i w i = n • μ ↔ ∀ i : Fin n, isCritEdge Abar i (σ i)`!
    (Proved via permutation orbit closure using `fin_pigeonhole` and injectivity of `σ`;
     uses standard `[propext, Classical.choice, Quot.sound]`, classified `Cl` in Table 2.) -/
theorem thm17_assignment_cycle_equality_iff_critical_cover {G : Type} [LinOrdAddCommGroup G] {n : Nat}
    (A : TMat G n) (u : TVec G n) (μ : G)
    (hpot : ∀ a b w, A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ)
    (σ σInv : Fin n → Fin n) (hL : ∀ i, σInv (σ i) = i) (hR : ∀ i, σ (σInv i) = i)
    (w : Fin n → G) (hw : ∀ i, A i (σ i) = some (w i)) :
    gListSum ((finList n).map w) = gNsmul n μ ↔
    ∀ i : Fin n, isCritEdge (shiftTMat A μ) i (σ i) := by
  have hpot_bar : ∀ a b wb, shiftTMat A μ a b = some wb → gLe (gSub (gAdd wb (u b)) (u a)) gZero := by
    intro a b wb hwb; unfold shiftTMat at hwb
    cases ha : A a b with
    | none => rw [ha] at hwb; cases hwb
    | some wa =>
        rw [ha] at hwb; have heq : gSub wa μ = wb := Option.some.inj hwb; subst heq
        have h1 := hpot a b wa ha
        have h2 := (gSub_nonpos (G := G)).mpr h1
        have hrearr : gSub (gAdd (gSub wa μ) (u b)) (u a) = gSub (gSub (gAdd wa (u b)) (u a)) μ := by
          unfold gSub; ac_rfl
        rw [hrearr]; exact h2
  have h2 := thm02_walk_telescoping_and_critical_edge_potential (shiftTMat A μ) u gZero hpot_bar
  constructor
  · intro heq i
    -- First show every `(j, σ j)` is tight in `A`, hence tight in `Abar` at `0`!
    have hsum_eq : gListSum ((finList n).map fun j => gSub (gAdd (w j) (u (σ j))) (u j)) =
                   gListSum ((finList n).map fun _ => μ) := by
      rw [gListSum_sub, gListSum_add, gListSum_perm_fin σ σInv hL hR u, gSub_add_cancel,
          gListSum_const, finList_length, heq]
    have htight_all : ∀ j : Fin n, gSub (gAdd (w j) (u (σ j))) (u j) = μ := fun j =>
      gListSum_eq_of_le (finList n) _ _ (fun k _ => hpot k (σ k) (w k) (hw k)) hsum_eq j (mem_finList j)
    -- Extract the finite cycle of `σ` starting at `i` via `fin_pigeonhole` + injectivity of `σ`!
    let orbit : Nat → Fin n := fun k => iterFn σ k i
    rcases fin_pigeonhole orbit with ⟨a, b, hab, _, horb⟩
    -- Cancel `a` applications of `σ` using `σInv` to get `iterFn σ (b - a) i = i`!
    have hcancel : ∀ k : Nat, ∀ x y : Fin n, iterFn σ k x = iterFn σ k y → x = y := by
      intro k; induction k with
      | zero => intro _ _ h; exact h
      | succ k ihk =>
          intro x y h
          apply ihk; have h1 := congrArg σInv h; simp only [iterFn] at h1; rw [hL, hL] at h1; exact h1
    have hret : iterFn σ (b - a) i = i := by
      apply hcancel a
      change iterFn σ a (iterFn σ (b - a) i) = iterFn σ a i
      rw [iterFn_add, show b - a + a = b by omega]
      exact horb.symm
    -- Build the walk of length `L = b - a ≥ 1` following `σ` from `i`!
    let mkOrbWalk : Nat → Fin n → List (Fin n) := fun len s =>
      Nat.rec (motive := fun _ => Fin n → List (Fin n)) (fun _ => [])
        (fun _ rec s' => σ s' :: rec (σ s')) len s
    have hwalk_prop : ∀ (len : Nat) (s : Fin n),
        walkEnd s (mkOrbWalk len s) = iterFn σ len s ∧
        (∀ e ∈ walkEdges s (mkOrbWalk len s), e.2 = σ e.1) ∧
        (1 ≤ len → (s, σ s) ∈ walkEdges s (mkOrbWalk len s)) := by
      intro len; induction len with
      | zero =>
          intro s; exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun h => by omega⟩
      | succ len ih =>
          intro s
          rcases ih (σ s) with ⟨hend', hedges', _⟩
          refine ⟨?_, ?_, ?_⟩
          · change walkEnd (σ s) (mkOrbWalk len (σ s)) = iterFn σ (len + 1) s
            rw [hend', iterFn_shift]
          · intro e he
            change e ∈ (s, σ s) :: walkEdges (σ s) (mkOrbWalk len (σ s)) at he
            rcases List.mem_cons.mp he with rfl | htail
            · rfl
            · exact hedges' e htail
          · intro _; exact List.mem_cons_self ..
    rcases hwalk_prop (b - a) i with ⟨hend_o, hedges_o, hmem_o⟩
    have hclosed : walkEnd i (mkOrbWalk (b - a) i) = i := by rw [hend_o, hret]
    have hall_tight_bar : ∀ e ∈ walkEdges i (mkOrbWalk (b - a) i),
        ∃ wb, shiftTMat A μ e.1 e.2 = some wb ∧ gSub (gAdd wb (u e.2)) (u e.1) = gZero := by
      intro e he
      have he2 : e.2 = σ e.1 := hedges_o e he
      refine ⟨gSub (w e.1) μ, ?_, ?_⟩
      · rw [he2]; unfold shiftTMat; rw [hw e.1]
      · rw [he2]
        have hrearr : gSub (gAdd (gSub (w e.1) μ) (u (σ e.1))) (u e.1) =
                      gSub (gSub (gAdd (w e.1) (u (σ e.1))) (u e.1)) μ := by unfold gSub; ac_rfl
        rw [hrearr, htight_all e.1, gSub_self]
    have hwt_bar := h2.2.2.2 i (mkOrbWalk (b - a) i) hclosed hall_tight_bar
    rw [gNsmul_zero_val] at hwt_bar
    exact ⟨i, mkOrbWalk (b - a) i, hclosed, hwt_bar, hmem_o (by omega)⟩
  · intro hcrit
    have htight_each : ∀ i : Fin n, gSub (gAdd (w i) (u (σ i))) (u i) = μ := by
      intro i
      rcases hcrit i with ⟨c, st, hend, hwt, hmem⟩
      rcases h2.2.2.1 c st gZero hend hwt (gNsmul_zero_val st.length).symm (i, σ i) hmem with ⟨wb, hbar, ht0⟩
      unfold shiftTMat at hbar; rw [hw i] at hbar
      have hwb : gSub (w i) μ = wb := Option.some.inj hbar; subst hwb
      have hrearr : gSub (gAdd (gSub (w i) μ) (u (σ i))) (u i) =
                    gSub (gSub (gAdd (w i) (u (σ i))) (u i)) μ := by unfold gSub; ac_rfl
      rw [hrearr] at ht0
      have h := congrArg (fun z => gAdd z μ) ht0
      rw [gAdd_sub_cancel, gZero_add] at h; exact h
    have hsum : gListSum ((finList n).map fun i => gSub (gAdd (w i) (u (σ i))) (u i)) =
                gListSum ((finList n).map fun _ => μ) := by
      congr 1; apply List.map_congr_left; intro i _; exact htight_each i
    rw [gListSum_sub, gListSum_add, gListSum_perm_fin σ σInv hL hR u, gSub_add_cancel,
        gListSum_const, finList_length] at hsum
    exact hsum

/-- Repeat a walk `cyc` `m` times. -/
def walkRepeat {n : Nat} (cyc : List (Fin n)) : Nat → List (Fin n)
  | 0 => []
  | m + 1 => cyc ++ walkRepeat cyc m

/-- Theorem 18 (Uniform Tropical Power-Growth Envelopes, Diagonal Ceiling, and Exact Periodic
    Critical-Cycle Attainment):
    Over ANY `LinOrdAddCommGroup G` (`n ≥ 1`) with potential `u` and ceiling `μ`:
    (i) Uniform entrywise power-growth bound: for ALL `k : Nat`, `i, j : Fin n`,
        `tMatPow A k i j = some w → w ≤ k • μ + (u i - u j) ∧ w ≤ k • μ + hilbertNorm u`;
    (ii) Diagonal ceiling: `tMatPow A k i i = some w → w ≤ k • μ`;
    (iii) Exact periodic critical-cycle attainment: if `cyc` is a closed walk at `c` of length `g`
          with critical weight `g • μ`, then for EVERY `m : Nat`,
          `tMatPow A (m * g) c c = some ((m * g) • μ)`! -/
theorem thm18_tropical_power_growth_and_periodic_critical_attainment
    {G : Type} [LinOrdAddCommGroup G] {n : Nat} (A : TMat G n) (u : TVec G n) (μ : G)
    (hpot : ∀ a b w, A a b = some w → gLe (gSub (gAdd w (u b)) (u a)) μ) :
    (∀ (k : Nat) (i j : Fin n) (w : G), tMatPow A k i j = some w →
      gLe w (gAdd (gNsmul k μ) (gSub (u i) (u j))) ∧
      gLe w (gAdd (gNsmul k μ) (hilbertNorm u))) ∧
    (∀ (k : Nat) (i : Fin n) (w : G), tMatPow A k i i = some w → gLe w (gNsmul k μ)) ∧
    (∀ (c : Fin n) (cyc : List (Fin n)),
      walkEnd c cyc = c → walkWeight A c cyc = some (gNsmul cyc.length μ) →
      ∀ m : Nat, tMatPow A (m * cyc.length) c c = some (gNsmul (m * cyc.length) μ)) := by
  have h2 := thm02_walk_telescoping_and_critical_edge_potential A u μ hpot
  have hentry : ∀ (k : Nat) (i j : Fin n) (w : G), tMatPow A k i j = some w →
      gLe w (gAdd (gNsmul k μ) (gSub (u i) (u j))) ∧
      gLe w (gAdd (gNsmul k μ) (hilbertNorm u)) := by
    intro k i j w hp
    rcases tMatPow_eq_some_exists_walk A k i j w hp with ⟨st, hlen, hend, hwt⟩
    have h1 := h2.1 i st w hwt
    rw [hlen, hend] at h1
    have h2' := gAdd_le_add_right h1 (gSub (u i) (u j))
    have hcancel : gAdd (gSub (gAdd w (u j)) (u i)) (gSub (u i) (u j)) = w := by
      unfold gSub
      calc gAdd (gAdd (gAdd w (u j)) (gNeg (u i))) (gAdd (u i) (gNeg (u j)))
          = gAdd w (gAdd (gAdd (u j) (gNeg (u j))) (gAdd (gNeg (u i)) (u i))) := by ac_rfl
        _ = w := by rw [gAdd_right_neg, gAdd_left_neg, gZero_add, gAdd_zero]
    rw [hcancel] at h2'
    refine ⟨h2', gLe_trans h2' (gAdd_le_add_left ?_ (gNsmul k μ))⟩
    unfold hilbertNorm
    exact gSub_le_sub (gLe_listMax (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩))
                      (gListMin_le (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩))
  have hdiag : ∀ (k : Nat) (i : Fin n) (w : G), tMatPow A k i i = some w → gLe w (gNsmul k μ) := by
    intro k i w hp
    have h1 := (hentry k i i w hp).1; rw [gSub_self, gAdd_zero] at h1; exact h1
  refine ⟨hentry, hdiag, ?_⟩
  · intro c cyc hend hwt m
    have hrep : ∀ r : Nat,
        (walkRepeat cyc r).length = r * cyc.length ∧
        walkEnd c (walkRepeat cyc r) = c ∧
        walkWeight A c (walkRepeat cyc r) = some (gNsmul (r * cyc.length) μ) := by
      intro r; induction r with
      | zero => exact ⟨by simp [walkRepeat], rfl, by simp [walkRepeat, walkWeight, gNsmul_zero]; rfl⟩
      | succ r ihr =>
          rcases ihr with ⟨hl, he, hw⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [walkRepeat, List.length_append, hl, Nat.succ_mul, Nat.add_comm]
          · simp only [walkRepeat, walkEnd_append, hend, he]
          · simp only [walkRepeat, walkWeight_append, hend, hwt, hw]
            change some (gAdd (gNsmul cyc.length μ) (gNsmul (r * cyc.length) μ)) =
                   some (gNsmul ((r + 1) * cyc.length) μ)
            rw [← gNsmul_add, Nat.succ_mul, Nat.add_comm]
    rcases hrep m with ⟨hl, he, hw⟩
    have hlo := walkWeight_le_tMatPow A c (walkRepeat cyc m)
    rw [hl, he, hw] at hlo
    cases hp : tMatPow A (m * cyc.length) c c with
    | none => rw [hp] at hlo; exact False.elim hlo
    | some w =>
        rw [hp] at hlo
        have hhi := hdiag (m * cyc.length) c w hp
        exact congrArg some (gLe_antisymm hhi hlo)

/-- Explicit 2×2 reducible matrix `[[0, 1], [-∞, -1]]` showing finite Kleene star fails without irreducibility. -/
def redMat2 : TMat Int 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0
  | 0, 1 => some 1
  | 1, 0 => none
  | _, _ => some (-1)

/-- Theorem 19 (Exact Hilbert-Kleene Column Distance Identity & Reducible-Matrix Obstruction Witness):
    (i) Exact Hilbert-Kleene Column Identity (resolving v1 Hydrogen's unremarked-identity note):
        For ANY no-positive-cycle `Abar` (`n ≥ 1`) with finite Kleene star `K i j`,
        `hilbertNorm (col i - col j) = -(K i j + K j i) = d_A(i, j)` IDENTICALLY for all `i, j`!
    (ii) Reducible-matrix obstruction: `kleeneStar redMat2 1 0 = none`, showing strong connectivity /
         irreducibility is genuinely necessary for a finite Kleene-star metric! -/
theorem thm19_hilbert_kleene_column_identity_and_reducible_obstruction :
    (∀ {G : Type} [LinOrdAddCommGroup G] {n : Nat}, 0 < n → ∀ (Abar : TMat G n),
      (∀ c steps wt, walkEnd c steps = c → walkWeight Abar c steps = some wt → gLe wt gZero) →
      ∀ (K : Fin n → Fin n → G), (∀ i j, kleeneStar Abar i j = some (K i j)) →
      ∀ i j : Fin n, hilbertNorm (fun r => gSub (K r i) (K r j)) = gNeg (gAdd (K i j) (K j i))) ∧
    kleeneStar redMat2 ⟨1, by omega⟩ ⟨0, by omega⟩ = none := by
  constructor
  · intro G _ n hn Abar hnpc K hK i j
    have h4 := thm04_kleene_star_no_pos_cycle_stabilization_and_eigenvector hn Abar hnpc
    have hdiagK : ∀ x, K x x = gZero := fun x => by
      have h1 := h4.2.1 x; rw [hK x x] at h1; exact Option.some.inj h1
    have hsubK : ∀ a b c, gLe (gAdd (K a b) (K b c)) (K a c) := fun a b c => by
      have h1 := h4.2.2.1 a b c; rw [hK a b, hK b c, hK a c] at h1; exact h1
    have hne : ((finList n).map fun r => gSub (K r i) (K r j)) ≠ [] := fun h =>
      finList_ne_nil hn (List.map_eq_nil_iff.mp h)
    have hmax_eq : gListMax gZero ((finList n).map fun r => gSub (K r i) (K r j)) = gNeg (K i j) := by
      apply gLe_antisymm
      · apply gListMax_le hne
        intro z hz; rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
        have h1 := hsubK r i j
        have h2 := gAdd_le_add_right h1 (gAdd (gNeg (K i j)) (gNeg (K r j)))
        have hL : gAdd (gAdd (K r i) (K i j)) (gAdd (gNeg (K i j)) (gNeg (K r j))) = gSub (K r i) (K r j) := by
          unfold gSub
          calc gAdd (gAdd (K r i) (K i j)) (gAdd (gNeg (K i j)) (gNeg (K r j)))
              = gAdd (gAdd (K r i) (gNeg (K r j))) (gAdd (K i j) (gNeg (K i j))) := by ac_rfl
            _ = gAdd (K r i) (gNeg (K r j)) := by rw [gAdd_right_neg, gAdd_zero]
        have hR : gAdd (K r j) (gAdd (gNeg (K i j)) (gNeg (K r j))) = gNeg (K i j) := by
          calc gAdd (K r j) (gAdd (gNeg (K i j)) (gNeg (K r j)))
              = gAdd (gNeg (K i j)) (gAdd (K r j) (gNeg (K r j))) := by ac_rfl
            _ = gNeg (K i j) := by rw [gAdd_right_neg, gAdd_zero]
        rw [hL, hR] at h2; exact h2
      · have hmem : gSub (K i i) (K i j) ∈ (finList n).map fun r => gSub (K r i) (K r j) :=
          List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
        have h1 := gLe_listMax (d := gZero) hmem
        rw [hdiagK i] at h1
        have h0 : gSub gZero (K i j) = gNeg (K i j) := by unfold gSub; exact gZero_add _
        rw [h0] at h1; exact h1
    have hmin_eq : gListMin gZero ((finList n).map fun r => gSub (K r i) (K r j)) = K j i := by
      apply gLe_antisymm
      · have hmem : gSub (K j i) (K j j) ∈ (finList n).map fun r => gSub (K r i) (K r j) :=
          List.mem_map.mpr ⟨j, mem_finList j, rfl⟩
        have h1 := gListMin_le (d := gZero) hmem
        rw [hdiagK j, gSub_zero] at h1; exact h1
      · apply gLe_listMin hne
        intro z hz; rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
        have h1 := hsubK r j i
        have h2 := gAdd_le_add_right h1 (gNeg (K r j))
        have hL : gAdd (gAdd (K r j) (K j i)) (gNeg (K r j)) = K j i := by
          calc gAdd (gAdd (K r j) (K j i)) (gNeg (K r j))
              = gAdd (K j i) (gAdd (K r j) (gNeg (K r j))) := by ac_rfl
            _ = K j i := by rw [gAdd_right_neg, gAdd_zero]
        rw [hL] at h2; exact h2
    unfold hilbertNorm; rw [hmax_eq, hmin_eq]
    unfold gSub; rw [gNeg_add]
  · decide

/-- Explicit 2×2 irreducible integer witness `W2 = [[0, -1], [-2, 0]]` (`μ = 0`, `K = [[0, -1], [-2, 0]]`). -/
def witMat2 : TMat Int 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => some 0
  | 0, 1 => some (-1)
  | 1, 0 => some (-2)
  | _, _ => some 0

/-- Concrete base-2 exponential `z ↦ 2^z` on `Int` into `QField`, proving `MaslovExp Int` non-vacuous! -/
def qPow2Int : Int → QField
  | Int.ofNat k => QField.ofNat (2 ^ k)
  | Int.negSucc k => QField.rat 1 (2 ^ (k + 1)) (Nat.pow_pos (by omega))

private theorem qPow2Int_add (a b : Int) : qPow2Int (a + b) = qPow2Int a * qPow2Int b := by
  have hmul_nat : ∀ m n : Nat,
      QField.ofNat (2 ^ (m + n)) = QField.ofNat (2 ^ m) * QField.ofNat (2 ^ n) := fun m n => by
    rw [Nat.pow_add, q_ofNat_mul]
  have hmix : ∀ m k : Nat,
      qPow2Int ((m : Int) + Int.negSucc k) =
      QField.ofNat (2 ^ m) * QField.rat 1 (2 ^ (k + 1)) (Nat.pow_pos (by omega)) := by
    intro m k
    by_cases hge : k + 1 ≤ m
    · have heq : (m : Int) + Int.negSucc k = Int.ofNat (m - (k + 1)) := by
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [heq]; dsimp only [qPow2Int]
      apply Quot.sound; unfold QRat.eqv QRat.mul
      simp only [Int.mul_one, Int.one_mul, Int.natCast_one, Int.natCast_mul]
      have hpow : (2 ^ (m - (k + 1))) * (2 ^ (k + 1)) = 2 ^ m := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hge]
      exact_mod_cast hpow
    · have heq : (m : Int) + Int.negSucc k = Int.negSucc (k - m) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]; dsimp only [qPow2Int]
      apply Quot.sound; unfold QRat.eqv QRat.mul
      simp only [Int.mul_one, Int.one_mul, Int.natCast_one, Int.natCast_mul]
      have hpow : 2 ^ (k + 1) = (2 ^ m) * (2 ^ (k - m + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast hpow
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          have : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
          rw [this]; exact hmul_nat m n
      | negSucc k => exact hmix m k
  | negSucc j =>
      cases b with
      | ofNat n =>
          rw [Int.add_comm, q_mul_comm]; exact hmix n j
      | negSucc k =>
          have hns : Int.negSucc j + Int.negSucc k = Int.negSucc (j + k + 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
          rw [hns]; dsimp only [qPow2Int]
          apply Quot.sound; unfold QRat.eqv QRat.mul
          simp only [Int.one_mul, Int.natCast_mul]
          have hpow : 2 ^ (j + 1) * 2 ^ (k + 1) = 2 ^ (j + k + 1 + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          exact_mod_cast hpow

private theorem qPow2Int_mono {a b : Int} (hab : a ≤ b) : qPow2Int a ≤ qPow2Int b := by
  have hpow_le : ∀ {m n : Nat}, m ≤ n → ((2 ^ m : Nat) : Int) ≤ ((2 ^ n : Nat) : Int) :=
    fun hmn => Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hmn)
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change QField.le (Quot.mk QRat.eqv ⟨↑(2 ^ m), 1, by omega⟩) (Quot.mk QRat.eqv ⟨↑(2 ^ n), 1, by omega⟩)
          rw [q_le_mk_iff]; unfold QRat.le; simp only [Int.natCast_one, Int.mul_one]
          exact hpow_le (Int.ofNat_le.mp hab)
      | negSucc k =>
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq] at hab; omega
  | negSucc j =>
      cases b with
      | ofNat n =>
          change QField.le (Quot.mk QRat.eqv ⟨1, 2 ^ (j + 1), Nat.pow_pos (by omega)⟩)
                           (Quot.mk QRat.eqv ⟨↑(2 ^ n), 1, by omega⟩)
          rw [q_le_mk_iff]; unfold QRat.le; simp only [Int.natCast_one, Int.mul_one]
          have hpos : 1 ≤ (2 ^ n) * (2 ^ (j + 1)) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
          exact_mod_cast hpos
      | negSucc k =>
          change QField.le (Quot.mk QRat.eqv ⟨1, 2 ^ (j + 1), Nat.pow_pos (by omega)⟩)
                           (Quot.mk QRat.eqv ⟨1, 2 ^ (k + 1), Nat.pow_pos (by omega)⟩)
          rw [q_le_mk_iff]; unfold QRat.le; simp only [Int.one_mul]
          rw [Int.negSucc_eq, Int.negSucc_eq] at hab
          exact hpow_le (by omega)

/-- Concrete `MaslovExp Int` instance `z ↦ 2^z` over `QField`. -/
def pow2Exp : MaslovExp Int where
  eval := qPow2Int
  eval_zero := rfl
  eval_nonneg := fun z => by
    cases z with
    | ofNat k => exact q_ofNat_nonneg (2 ^ k)
    | negSucc k =>
        change QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩)
                         (Quot.mk QRat.eqv ⟨1, 2 ^ (k + 1), Nat.pow_pos (by omega)⟩)
        rw [q_le_mk_iff]; unfold QRat.le; simp
  eval_add := qPow2Int_add
  eval_mono := fun {a b} h => qPow2Int_mono h

/-- Theorem 20 (Concrete Non-Vacuity Witness Atlas):
    Explicitly certifies on concrete `Int` and `QField` witnesses that every pillar is non-vacuous:
    (i) Exact Kleene star `K(0,1) = -1, K(1,0) = -2`, Kleene metric `d_A(0,1) = 3 = ‖col_0 - col_1‖_H`;
    (ii) Exact single-edge thresholds: off-diagonal `δ*_{01} = -(-1 + (-2)) = 3`, self-loop `δ*_{00} = 0`;
    (iii) Assignment-cycle attainment vs strict gap: `id` achieves `0 + 0 = 0 = 2·μ`, swap gives `-1 + -2 = -3 < 0`;
    (iv) Live `maslovMat` / `qMatTrace` `B = 2` Maslov trace sandwich on `witMat2` at `k = 2`:
         `qMatTrace (qMatPow (maslovMat pow2Exp witMat2) 2) = 9/4` and `1 ≤ 9/4 ≤ 8`! -/
theorem thm20_concrete_nonvacuity_witness_atlas :
    (kleeneStar witMat2 ⟨0, by omega⟩ ⟨1, by omega⟩ = some (-1) ∧
     kleeneStar witMat2 ⟨1, by omega⟩ ⟨0, by omega⟩ = some (-2) ∧
     hilbertNorm (fun r : Fin 2 =>
       gSub (match kleeneStar witMat2 r ⟨0, by omega⟩ with | some w => w | none => 0)
            (match kleeneStar witMat2 r ⟨1, by omega⟩ with | some w => w | none => 0)) = (3 : Int)) ∧
    (gSub (gNeg (-2 : Int)) (-1 : Int) = (3 : Int) ∧
     gSub (gNeg (0 : Int)) (0 : Int) = (0 : Int)) ∧
    (gListSum ((finList 2).map fun i => match witMat2 i i with | some w => w | none => 0) = (0 : Int) ∧
     gListSum ((finList 2).map fun i =>
       match witMat2 i ⟨1 - i.val, by omega⟩ with | some w => w | none => 0) = (-3 : Int)) ∧
    (qMatTrace (qMatPow (maslovMat pow2Exp witMat2) 2) = QField.rat 9 4 (by omega) ∧
     QField.ofNat 1 ≤ qMatTrace (qMatPow (maslovMat pow2Exp witMat2) 2) ∧
     qMatTrace (qMatPow (maslovMat pow2Exp witMat2) 2) ≤ QField.ofNat 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · have htr : qMatTrace (qMatPow (maslovMat pow2Exp witMat2) 2) = QField.rat 9 4 (by omega) := by
      simp only [qMatTrace, qMatPow, qMatMul, qMatId, finList, List.range, List.range.loop, List.pmap,
                 List.map_cons, List.map_nil, qSum, maslovMat, pow2Exp, witMat2, qPow2Int,
                 Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff,
                 q_mul_one, q_mul_zero, q_add_zero, q_zero_add]
      apply Quot.sound
      unfold QRat.eqv QRat.add QRat.mul
      decide
    refine ⟨htr, ?_, ?_⟩
    · rw [htr]
      change QField.le (Quot.mk QRat.eqv ⟨1, 1, by omega⟩) (Quot.mk QRat.eqv ⟨9, 4, by omega⟩)
      rw [q_le_mk_iff]; unfold QRat.le; decide
    · rw [htr]
      change QField.le (Quot.mk QRat.eqv ⟨9, 4, by omega⟩) (Quot.mk QRat.eqv ⟨8, 1, by omega⟩)
      rw [q_le_mk_iff]; unfold QRat.le; decide

end AssignmentPowerAndWitnesses

end TropicalKleeneV2
