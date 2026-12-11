-- Prove2me | solution 1 for Kissing4Arithmetic.root_eval_eq_power_basis
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:56:49.455906+00:00
-- url     : https://prove2.me/submissions/e6b1ceb4-a681-4ea6-bed8-2695ce8b8a94

import Definitions.hex_c6.hex_f9.Def_KissingNumberFourPowerBasis

set_option Elab.async false
set_option autoImplicit false

namespace Bernstein

section Ring

variable {R : Type*} [CommRing R]


theorem interpolate_step (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x (step x a) i = interpolate (n + 1) x a i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]

theorem interpolate_blend (n : ℕ) (x y : R) (a b : ℕ → R) (i : ℕ) :
    interpolate n x (fun j => (1 - y) * a j + y * b j) i =
      (1 - y) * interpolate n x a i + y * interpolate n x b i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]; ring

theorem interpolate_shift (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x (fun j => a (j + 1)) i = interpolate n x a (i + 1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]

theorem interpolate_congr (n : ℕ) (x : R) (a b : ℕ → R) (i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i + n → a j = b j) :
    interpolate n x a i = interpolate n x b i := by
  induction n generalizing i with
  | zero => exact h i (le_refl i) (by simp)
  | succ n ih =>
    simp only [interpolate, step]
    rw [ih i (fun j hj hj' => h j hj (by omega)),
      ih (i + 1) (fun j hj hj' => h j (by omega) (by omega))]

/-- The coefficients on the first part of an interval split at `p`. -/
def leftChild (p : R) (a : ℕ → R) (j : ℕ) : R := interpolate j p a 0

/-- The coefficients on the second part of an interval split at `p`. -/
def rightChild (n : ℕ) (p : R) (a : ℕ → R) (j : ℕ) : R := interpolate (n - j) p a j

theorem step_leftChild (x p : R) (a : ℕ → R) :
    step x (leftChild p a) = leftChild p (step (p * x) a) := by
  funext j
  simp only [step, leftChild]
  rw [← interpolate_step j p a 0, ← interpolate_blend]
  congr 1
  funext k
  simp only [step]
  ring

theorem interpolate_leftChild (n : ℕ) (x p : R) (a : ℕ → R) :
    interpolate n x (leftChild p a) 0 = interpolate n (p * x) a 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [← interpolate_step, step_leftChild, ih, interpolate_step]

theorem step_rightChild (n : ℕ) (x p : R) (a : ℕ → R) (j : ℕ) (hj : j ≤ n) :
    step x (rightChild (n + 1) p a) j = rightChild n p (step (p + (1 - p) * x) a) j := by
  have h₁ : n + 1 - j = n - j + 1 := by omega
  have h₂ : n + 1 - (j + 1) = n - j := by omega
  unfold step rightChild
  rw [h₁, h₂, ← interpolate_step, ← interpolate_shift, ← interpolate_blend]
  congr 1
  funext k
  simp only [step]
  ring

theorem interpolate_rightChild (n : ℕ) (x p : R) (a : ℕ → R) :
    interpolate n x (rightChild n p a) 0 = interpolate n (p + (1 - p) * x) a 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [← interpolate_step]
    have h := interpolate_congr n x (step x (rightChild (n + 1) p a))
      (rightChild n p (step (p + (1 - p) * x) a)) 0
      (fun j _ hj => step_rightChild n x p a j (by omega))
    rw [h, ih, interpolate_step]

theorem interpolate_comm (n m : ℕ) (x y : R) (a : ℕ → ℕ → R) (i j : ℕ) :
    interpolate n x (fun k => interpolate m y (a k) j) i =
      interpolate m y (fun l => interpolate n x (fun k => a k l) i) j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [interpolate, step, ih]
    rw [interpolate_blend]


theorem tensorEval_swap12 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₂ n₁ n₃ (fun j i k => a i j k) v u w := by
  unfold tensorEval
  exact interpolate_comm n₁ n₂ u v (fun i j => interpolate n₃ w (a i j) 0) 0 0

theorem tensorEval_swap23 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₁ n₃ n₂ (fun i k j => a i j k) u w v := by
  unfold tensorEval
  congr 1
  funext i
  exact interpolate_comm n₂ n₃ v w (a i) 0 0

theorem tensorEval_left1 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a r j k) i) u v w =
      tensorEval n₁ n₂ n₃ a (p * u) v w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a r j k) i) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a (p * u) v w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => leftChild p (fun r => a r j k) i) v u w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => a i j k) v (p * u) w]
  unfold tensorEval
  congr 1
  funext j
  congr 1
  funext k
  exact interpolate_leftChild n₁ u p (fun i => a i j k)

theorem tensorEval_right1 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₁ p (fun r => a r j k) i) u v w =
      tensorEval n₁ n₂ n₃ a (p + (1 - p) * u) v w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => rightChild n₁ p (fun r => a r j k) i) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a (p + (1 - p) * u) v w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => rightChild n₁ p (fun r => a r j k) i) v u w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => a i j k) v (p + (1 - p) * u) w]
  unfold tensorEval
  congr 1
  funext j
  congr 1
  funext k
  exact interpolate_rightChild n₁ u p (fun i => a i j k)


theorem tensorEval_left2 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i r k) j) u v w =
      tensorEval n₁ n₂ n₃ a u (p * v) w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i r k) j) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a u (p * v) w]
  exact tensorEval_left1 n₂ n₁ n₃ (fun j i k => a i j k) v u w p

theorem tensorEval_right2 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₂ p (fun r => a i r k) j) u v w =
      tensorEval n₁ n₂ n₃ a u (p + (1 - p) * v) w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => rightChild n₂ p (fun r => a i r k) j) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a u (p + (1 - p) * v) w]
  exact tensorEval_right1 n₂ n₁ n₃ (fun j i k => a i j k) v u w p

theorem tensorEval_left3 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i j r) k) u v w =
      tensorEval n₁ n₂ n₃ a u v (p * w) := by
  rw [tensorEval_swap23 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i j r) k) u v w,
    tensorEval_swap23 n₁ n₂ n₃ a u v (p * w)]
  exact tensorEval_left2 n₁ n₃ n₂ (fun i k j => a i j k) u w v p

theorem tensorEval_right3 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₃ p (fun r => a i j r) k) u v w =
      tensorEval n₁ n₂ n₃ a u v (p + (1 - p) * w) := by
  rw [tensorEval_swap23 n₁ n₂ n₃ (fun i j k => rightChild n₃ p (fun r => a i j r) k) u v w,
    tensorEval_swap23 n₁ n₂ n₃ a u v (p + (1 - p) * w)]
  exact tensorEval_right2 n₁ n₃ n₂ (fun i k j => a i j k) u w v p

theorem map_interpolate {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (x : R)
    (a : ℕ → R) (i : ℕ) :
    f (interpolate n x a i) = interpolate n (f x) (fun j => f (a j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, map_add, map_mul, map_sub, map_one, ih]

/-- The ordinary Bernstein basis function with its binomial coefficient. -/
def basis (n k : ℕ) (x : R) : R := (Nat.choose n k : R) * x ^ k * (1 - x) ^ (n - k)

@[simp] theorem basis_zero (n : ℕ) (x : R) : basis n 0 x = (1 - x) ^ n := by simp [basis]

theorem basis_eq_zero_of_lt (n k : ℕ) (x : R) (h : n < k) : basis n k x = 0 := by
  simp [basis, Nat.choose_eq_zero_of_lt h]

theorem basis_succ (n k : ℕ) (x : R) (hk : k ≤ n) :
    basis (n + 1) (k + 1) x = (1 - x) * basis n (k + 1) x + x * basis n k x := by
  rcases hk.lt_or_eq with hk | rfl
  · have h : n - k = n - (k + 1) + 1 := by omega
    simp only [basis, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
    rw [h, pow_succ (1 - x), pow_succ x]
    ring
  · rw [basis_eq_zero_of_lt k (k + 1) x (by omega)]
    simp [basis, pow_succ, mul_comm]

theorem interpolate_eq_sum (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x a i = ∑ k ∈ Finset.range (n + 1), basis n k x * a (i + k) := by
  induction n generalizing a with
  | zero => simp [interpolate, basis]
  | succ n ih =>
    rw [← interpolate_step, ih]
    have hpad : (∑ k ∈ Finset.range (n + 1), (1 - x) * basis n (k + 1) x * a (i + (k + 1))) =
        ∑ k ∈ Finset.range n, (1 - x) * basis n (k + 1) x * a (i + (k + 1)) := by
      rw [Finset.sum_range_succ, basis_eq_zero_of_lt n (n + 1) x (by omega)]
      simp
    calc
      _ = (∑ k ∈ Finset.range (n + 1), (1 - x) * basis n k x * a (i + k)) +
          (∑ k ∈ Finset.range (n + 1), x * basis n k x * a (i + (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [step, ← Nat.add_assoc]
        ring
      _ = (∑ k ∈ Finset.range (n + 1),
            ((1 - x) * basis n (k + 1) x + x * basis n k x) * a (i + (k + 1))) +
          (1 - x) * basis n 0 x * a (i + 0) := by
        rw [Finset.sum_range_succ' (f := fun k => (1 - x) * basis n k x * a (i + k)), ← hpad]
        simp only [add_mul, Finset.sum_add_distrib]
        abel
      _ = _ := by
        rw [Finset.sum_range_succ' (f := fun k => basis (n + 1) k x * a (i + k))]
        congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          have hk' : k ≤ n := by simpa using hk
          rw [basis_succ n k x hk']
        · simp [basis_zero]
          ring

theorem tensorEval_eq_sum (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w =
      ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₂ + 1), ∑ k ∈ Finset.range (n₃ + 1),
        basis n₁ i u * basis n₂ j v * basis n₃ k w * a i j k := by
  simp only [tensorEval, interpolate_eq_sum, zero_add, Finset.mul_sum, mul_assoc]


theorem interpolate_mul (n : ℕ) (t c : R) (a : ℕ → R) (i : ℕ) :
    interpolate n t (fun j => c * a j) i = c * interpolate n t a i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]; ring

theorem tensorEval_mul (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w c : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => c * a i j k) u v w =
      c * tensorEval n₁ n₂ n₃ a u v w := by
  simp only [tensorEval, interpolate_mul]

theorem tensorEval_congr (n₁ n₂ n₃ : ℕ) (a b : ℕ → ℕ → ℕ → R) (u v w : R)
    (h : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k = b i j k) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₁ n₂ n₃ b u v w := by
  apply interpolate_congr
  intro i _ hi
  apply interpolate_congr
  intro j _ hj
  apply interpolate_congr
  intro k _ hk
  exact h i j k (by omega) (by omega) (by omega)

end Ring

section Real

theorem interpolate_nonpos (n : ℕ) (x : ℝ) (a : ℕ → ℝ) (i : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : ∀ j, i ≤ j → j ≤ i + n → a j ≤ 0) : interpolate n x a i ≤ 0 := by
  induction n generalizing i with
  | zero => exact ha i (le_refl i) (by simp)
  | succ n ih =>
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₁)
        (ih i (fun j hj hj' => ha j hj (by omega))))
      (mul_nonpos_of_nonneg_of_nonpos hx₀
        (ih (i + 1) (fun j hj hj' => ha j (by omega) (by omega))))

theorem interpolate_neg (n : ℕ) (x : ℝ) (a : ℕ → ℝ) (i : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : ∀ j, i ≤ j → j ≤ i + n → a j < 0) : interpolate n x a i < 0 := by
  induction n generalizing i with
  | zero => exact ha i (le_refl i) (by simp)
  | succ n ih =>
    have h₀ := ih i (fun j hj hj' => ha j hj (by omega))
    have h₁ := ih (i + 1) (fun j hj hj' => ha j (by omega) (by omega))
    change (1 - x) * _ + x * _ < 0
    by_cases h : 0 < x
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₁) h₀.le)
        (mul_neg_of_pos_of_neg h h₁)
    · have h' : x = 0 := le_antisymm (le_of_not_gt h) hx₀
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr (by rw [h']; norm_num)) h₀)
        (mul_nonpos_of_nonneg_of_nonpos hx₀ h₁.le)

theorem tensorEval_nonpos (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (u v w : ℝ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k ≤ 0) : tensorEval n₁ n₂ n₃ a u v w ≤ 0 := by
  apply interpolate_nonpos _ _ _ _ hu₀ hu₁
  intro i _ hi
  apply interpolate_nonpos _ _ _ _ hv₀ hv₁
  intro j _ hj
  apply interpolate_nonpos _ _ _ _ hw₀ hw₁
  intro k _ hk
  exact ha i j k (by omega) (by omega) (by omega)

theorem tensorEval_neg (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (u v w : ℝ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k < 0) : tensorEval n₁ n₂ n₃ a u v w < 0 := by
  apply interpolate_neg _ _ _ _ hu₀ hu₁
  intro i _ hi
  apply interpolate_neg _ _ _ _ hv₀ hv₁
  intro j _ hj
  apply interpolate_neg _ _ _ _ hw₀ hw₁
  intro k _ hk
  exact ha i j k (by omega) (by omega) (by omega)

end Real

section Integer


theorem halfSum_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (halfSum n a i : ℝ) = (2 : ℝ) ^ n * interpolate n (1 / 2) (fun j => (a j : ℝ)) i := by
  rw [interpolate_eq_sum, Finset.mul_sum]
  simp only [halfSum, Int.cast_sum, Int.cast_mul, ← Nat.choose_eq_fast_choose, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k ≤ n := by simpa using hk
  have hfac : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) = 1 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' h, ← mul_pow]
    norm_num
  simp only [basis]
  calc
    (n.choose k : ℝ) * (a (i + k) : ℝ) =
        (n.choose k : ℝ) * (a (i + k) : ℝ) *
          ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k)) := by rw [hfac, mul_one]
    _ = _ := by ring


theorem leftHalf_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (hi : i ≤ n) :
    (leftHalf n a i : ℝ) = (2 : ℝ) ^ n * leftChild (1 / 2) (fun j => (a j : ℝ)) i := by
  simp only [leftHalf, leftChild, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, halfSum_cast]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem rightHalf_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (hi : i ≤ n) :
    (rightHalf n a i : ℝ) = (2 : ℝ) ^ n * rightChild n (1 / 2) (fun j => (a j : ℝ)) i := by
  simp only [rightHalf, rightChild, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, halfSum_cast]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]


@[simp] theorem coefficient_tabulate (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ)
    (hi : i ≤ n₁) (hj : j ≤ n₂) (hk : k ≤ n₃) : coefficient (tabulate n₁ n₂ n₃ f) i j k = f i j k := by
  simp [coefficient, tabulate, hi, hj, hk, getElem?_pos]




private noncomputable def childCoord (right : Bool) (t : ℝ) : ℝ :=
  if right then 1 / 2 + (1 - 1 / 2) * t else (1 / 2) * t

noncomputable def bisectedEval (d : Degrees) (a : IntTensor) (axis : Axis) (right : Bool) (u v w : ℝ) : ℝ :=
  match axis with
  | .x => intEval d a (childCoord right u) v w
  | .y => intEval d a u (childCoord right v) w
  | .z => intEval d a u v (childCoord right w)

theorem intEval_bisectCoefficients (d : Degrees) (a : IntTensor) (axis : Axis) (right : Bool)
    (u v w : ℝ) : intEval d (bisectCoefficients d a axis right) u v w =
      (2 : ℝ) ^ d.atAxis axis * bisectedEval d a axis right u v w := by
  cases axis <;> cases right
  all_goals
    simp only [intEval, bisectedEval, Degrees.atAxis, childCoord, Bool.false_eq_true, ↓reduceIte]
  · rw [← tensorEval_left1, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hi
  · rw [← tensorEval_right1, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hi
  · rw [← tensorEval_left2, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hj
  · rw [← tensorEval_right2, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hj
  · rw [← tensorEval_left3, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hk
  · rw [← tensorEval_right3, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hk


theorem checkCoefficients_sound (d : Degrees) (a : IntTensor) (p : ℤ → Bool)
    (h : checkCoefficients d a p = true) (i j k : ℕ) (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    p (coefficient a i j k) = true := by
  simp only [checkCoefficients, List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
  exact h i hi j hj k hk


end Integer

end Bernstein

namespace Bernstein


def Interval.Proper (b : Interval) : Prop := b.lower < b.upper

def Interval.Contains (b : Interval) (x : ℝ) : Prop := (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)



theorem Interval.normalized_mem (b : Interval) (hb : b.Proper) (x : ℝ) (hx : b.Contains x) :
    0 ≤ b.normalized x ∧ b.normalized x ≤ 1 := by
  have hwidth : 0 < (b.upper : ℝ) - (b.lower : ℝ) := by
    apply sub_pos.mpr
    exact_mod_cast hb
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hwidth.le,
    (div_le_iff₀ hwidth).mpr (by simpa using sub_le_sub_right hx.2 (b.lower : ℝ))⟩

theorem Interval.half_proper (b : Interval) (hb : b.Proper) (right : Bool) : (b.half right).Proper := by
  cases right <;> simp only [half, Proper, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Proper at hb <;> linarith

theorem Interval.half_contains (b : Interval) (x : ℝ) (hx : b.Contains x) :
    (b.half false).Contains x ∨ (b.half true).Contains x := by
  rcases le_total x (((b.lower + b.upper) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

theorem Interval.childCoord_normalized (b : Interval) (hb : b.Proper) (right : Bool) (x : ℝ) :
    childCoord right ((b.half right).normalized x) = b.normalized x := by
  have hb' : (b.lower : ℝ) < (b.upper : ℝ) := by exact_mod_cast hb
  have hne : (b.upper : ℝ) - (b.lower : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hb')
  cases right with
  | false =>
    change (1 / 2 : ℝ) * ((x - (b.lower : ℝ)) /
      ((((b.lower + b.upper) / 2 : ℚ) : ℝ) - (b.lower : ℝ))) =
      (x - (b.lower : ℝ)) / ((b.upper : ℝ) - (b.lower : ℝ))
    push_cast
    rw [show ((b.lower : ℝ) + (b.upper : ℝ)) / 2 - (b.lower : ℝ) =
      ((b.upper : ℝ) - (b.lower : ℝ)) / 2 by ring]
    field_simp [hne]
  | true =>
    change (1 / 2 : ℝ) + (1 - 1 / 2) * ((x - (((b.lower + b.upper) / 2 : ℚ) : ℝ)) /
      ((b.upper : ℝ) - (((b.lower + b.upper) / 2 : ℚ) : ℝ))) =
      (x - (b.lower : ℝ)) / ((b.upper : ℝ) - (b.lower : ℝ))
    push_cast
    rw [show (b.upper : ℝ) - ((b.lower : ℝ) + (b.upper : ℝ)) / 2 =
      ((b.upper : ℝ) - (b.lower : ℝ)) / 2 by ring]
    field_simp [hne]
    ring


def Box.Proper (b : Box) : Prop := b.x.Proper ∧ b.y.Proper ∧ b.z.Proper

def Box.Contains (b : Box) (u v w : ℝ) : Prop := b.x.Contains u ∧ b.y.Contains v ∧ b.z.Contains w


theorem Box.half_proper (b : Box) (hb : b.Proper) (axis : Axis) (right : Bool) :
    (b.half axis right).Proper := by
  rcases hb with ⟨hx, hy, hz⟩
  cases axis with
  | x => exact ⟨b.x.half_proper hx right, hy, hz⟩
  | y => exact ⟨hx, b.y.half_proper hy right, hz⟩
  | z => exact ⟨hx, hy, b.z.half_proper hz right⟩

theorem Box.half_contains (b : Box) (axis : Axis) (u v w : ℝ) (h : b.Contains u v w) :
    (b.half axis false).Contains u v w ∨ (b.half axis true).Contains u v w := by
  rcases h with ⟨hu, hv, hw⟩
  cases axis with
  | x => exact (b.x.half_contains u hu).imp (fun h => ⟨h, hv, hw⟩) (fun h => ⟨h, hv, hw⟩)
  | y => exact (b.y.half_contains v hv).imp (fun h => ⟨hu, h, hw⟩) (fun h => ⟨hu, h, hw⟩)
  | z => exact (b.z.half_contains w hw).imp (fun h => ⟨hu, hv, h⟩) (fun h => ⟨hu, hv, h⟩)


theorem Box.eval_half (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (axis : Axis) (right : Bool) (u v w : ℝ) :
    (b.half axis right).eval d (bisectCoefficients d a axis right) u v w =
      (2 : ℝ) ^ d.atAxis axis * b.eval d a u v w := by
  unfold eval
  rw [intEval_bisectCoefficients]
  cases axis <;> simp only [bisectedEval, half]
  · rw [b.x.childCoord_normalized hb.1 right u]
  · rw [b.y.childCoord_normalized hb.2.1 right v]
  · rw [b.z.childCoord_normalized hb.2.2 right w]

theorem Box.eval_nonpos (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (hCheck : checkCoefficients d a (fun z => decide (z ≤ 0)) = true)
    (u v w : ℝ) (h : b.Contains u v w) : b.eval d a u v w ≤ 0 := by
  obtain ⟨hu₀, hu₁⟩ := b.x.normalized_mem hb.1 u h.1
  obtain ⟨hv₀, hv₁⟩ := b.y.normalized_mem hb.2.1 v h.2.1
  obtain ⟨hw₀, hw₁⟩ := b.z.normalized_mem hb.2.2 w h.2.2
  apply tensorEval_nonpos _ _ _ _ _ _ _ hu₀ hu₁ hv₀ hv₁ hw₀ hw₁
  intro i j k hi hj hk
  exact_mod_cast of_decide_eq_true (checkCoefficients_sound _ _ _ hCheck i j k hi hj hk)

theorem Box.eval_neg (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (hCheck : checkCoefficients d a (fun z => decide (z < 0)) = true)
    (u v w : ℝ) (h : b.Contains u v w) : b.eval d a u v w < 0 := by
  obtain ⟨hu₀, hu₁⟩ := b.x.normalized_mem hb.1 u h.1
  obtain ⟨hv₀, hv₁⟩ := b.y.normalized_mem hb.2.1 v h.2.1
  obtain ⟨hw₀, hw₁⟩ := b.z.normalized_mem hb.2.2 w h.2.2
  apply tensorEval_neg _ _ _ _ _ _ _ hu₀ hu₁ hv₀ hv₁ hw₀ hw₁
  intro i j k hi hj hk
  exact_mod_cast of_decide_eq_true (checkCoefficients_sound _ _ _ hCheck i j k hi hj hk)


theorem checkTree_sound (polyDegree gramDegree : Degrees) (tree : SignTree) (b : Box)
    (poly gram : IntTensor) (hCheck : checkTree polyDegree gramDegree b poly gram tree = true)
    (hb : b.Proper) (u v w : ℝ) (h : b.Contains u v w) (huv : u ≤ v) (hvw : v ≤ w)
    (hGram : 0 ≤ b.eval gramDegree gram u v w) : b.eval polyDegree poly u v w ≤ 0 := by
  induction tree generalizing b poly gram with
  | polynomial => exact b.eval_nonpos hb polyDegree poly hCheck u v w h
  | outsideGram => exact ((b.eval_neg hb gramDegree gram hCheck u v w h).not_ge hGram).elim
  | outsideOrder =>
    have hout : b.y.upper < b.x.lower ∨ b.z.upper < b.y.lower := of_decide_eq_true hCheck
    rcases hout with hout | hout
    · have hout' : (b.y.upper : ℝ) < (b.x.lower : ℝ) := by exact_mod_cast hout
      exact (hout'.not_ge (h.1.1.trans (huv.trans h.2.1.2))).elim
    · have hout' : (b.z.upper : ℝ) < (b.y.lower : ℝ) := by exact_mod_cast hout
      exact (hout'.not_ge (h.2.1.1.trans (hvw.trans h.2.2.2))).elim
  | split axis left right ihLeft ihRight =>
    simp only [checkTree, Bool.and_eq_true] at hCheck
    rcases b.half_contains axis u v w h with hl | hr
    · have hGramLeft : 0 ≤ (b.half axis false).eval gramDegree
          (bisectCoefficients gramDegree gram axis false) u v w := by
        rw [b.eval_half hb]
        positivity
      have hLeft := ihLeft (b.half axis false) (bisectCoefficients polyDegree poly axis false)
        (bisectCoefficients gramDegree gram axis false) hCheck.1 (b.half_proper hb axis false) hl hGramLeft
      rw [b.eval_half hb] at hLeft
      exact nonpos_of_mul_nonpos_right hLeft (by positivity)
    · have hGramRight : 0 ≤ (b.half axis true).eval gramDegree
          (bisectCoefficients gramDegree gram axis true) u v w := by
        rw [b.eval_half hb]
        positivity
      have hRight := ihRight (b.half axis true) (bisectCoefficients polyDegree poly axis true)
        (bisectCoefficients gramDegree gram axis true) hCheck.2 (b.half_proper hb axis true) hr hGramRight
      rw [b.eval_half hb] at hRight
      exact nonpos_of_mul_nonpos_right hRight (by positivity)

end Bernstein

namespace FourDimCert

open Bernstein

theorem rootBox_proper : rootBox.Proper := by
  norm_num [rootBox, Box.Proper, Interval.Proper]

theorem rootGram_eval (u v w : ℝ) :
    rootBox.eval rootGramDegree rootGram u v w =
      32 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) := by
  norm_num [Box.eval, rootBox, Interval.normalized, rootGramDegree, rootGram,
    intEval, tensorEval, interpolate, step, coefficient]
  ring

theorem rootPoly_nonpos (valid : checkTree rootPolyDegree rootGramDegree rootBox rootPoly rootGram certTree = true)
    (u v w : ℝ) (hu : -1 ≤ u) (hw : w ≤ 1 / 2) (huv : u ≤ v) (hvw : v ≤ w)
    (hGram : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    rootBox.eval rootPolyDegree rootPoly u v w ≤ 0 := by
  refine checkTree_sound rootPolyDegree rootGramDegree certTree rootBox rootPoly rootGram valid
    rootBox_proper u v w ?_ huv hvw ?_
  · have hu' : u ≤ 1 / 2 := le_trans huv (le_trans hvw hw)
    have hv' : -1 ≤ v := le_trans hu huv
    have hv'' : v ≤ 1 / 2 := le_trans hvw hw
    have hw' : -1 ≤ w := le_trans hv' hvw
    simpa [rootBox, Box.Contains, Interval.Contains] using
      And.intro (And.intro hu hu') (And.intro (And.intro hv' hv'') (And.intro hw' hw))
  · rw [rootGram_eval]
    positivity

end FourDimCert

set_option autoImplicit false

namespace Kissing4Arithmetic

open Finset

def basis (d i : ℕ) (x : ℝ) : ℝ :=
  (d.choose i : ℝ) * x ^ i * (1 - x) ^ (d - i)

private theorem sum_basis (d : ℕ) (x : ℝ) :
    ∑ i ∈ range (d + 1), basis d i x = 1 := by
  simpa [basis, mul_comm, mul_left_comm, mul_assoc] using (add_pow x (1 - x) d).symm

theorem expand_pow (d m : ℕ) (hm : m ≤ d) (x : ℝ) :
    (∑ i ∈ range (d + 1), (i.choose m : ℝ) * basis d i x) =
      (d.choose m : ℝ) * x ^ m := by
  have split : d + 1 = m + (d - m + 1) := by omega
  conv_lhs =>
    rw [split, sum_range_add]
  have early :
      ∑ i ∈ range m, (i.choose m : ℝ) * basis d i x = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [early, zero_add]
  calc
    _ = ∑ i ∈ range (d - m + 1), ((d.choose m : ℝ) * x ^ m) * basis (d - m) i x := by
      refine sum_congr rfl ?_
      intro i hi
      have h₁ : m ≤ m + i := by omega
      have h₂ : m + i - m = i := by omega
      have h₃ : d - (m+i) = d-m-i := by omega
      have hc := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_mul (n := d) h₁)
      push_cast at hc
      rw [h₂] at hc
      unfold basis
      rw [pow_add, h₃]
      linear_combination x^m*x^i*(1-x)^(d-m-i) * hc
    _ = _ := by rw [← mul_sum, sum_basis, mul_one]

def affineCoeff (d m i : ℕ) : ℚ :=
  ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (-1) ^ (m - j) * (3/2) ^ j *
    (i.choose j : ℚ) / (d.choose j : ℚ)

theorem expand_affine_pow (d m : ℕ) (hm : m ≤ d) (x : ℝ) :
    (∑ i ∈ range (d + 1), (affineCoeff d m i : ℝ) * basis d i x) =
      (-1 + (3/2)*x) ^ m := by
  simp only [affineCoeff, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range (m + 1), ((m.choose j : ℝ) * (-1) ^ (m - j) * (3 / 2) ^ j /
        (d.choose j : ℝ)) * (∑ i ∈ range (d + 1), (i.choose j : ℝ) * basis d i x) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [add_comm (-1 : ℝ), add_pow]
      apply sum_congr rfl
      intro j hj
      have hjd : j ≤ d := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hm
      rw [expand_pow d j hjd]
      have hd : (d.choose j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hjd).ne'
      field_simp
      ring



def Term.affineCoefficient (a : Term) (d i j k : ℕ) : ℚ :=
  (a.coefficient : ℚ) * affineCoeff d a.xDegree i *
    affineCoeff d a.yDegree j * affineCoeff d a.zDegree k

def initialCoeff (d : ℕ) (p : List Term) (i j k : ℕ) : ℚ :=
  (p.map fun a => a.affineCoefficient d i j k).sum


def gridEval (d : ℕ) (a : ℕ → ℕ → ℕ → ℚ) (x y z : ℝ) : ℝ :=
  ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), ∑ k ∈ range (d + 1),
    (a i j k : ℝ) * basis d i x * basis d j y * basis d k z

private theorem reverse_grid_sum (d : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), ∑ k ∈ range (d + 1), f i j k) =
    ∑ k ∈ range (d + 1), ∑ j ∈ range (d + 1), ∑ i ∈ range (d + 1), f i j k := by
  calc
    _ = ∑ i ∈ range (d + 1), ∑ k ∈ range (d + 1), ∑ j ∈ range (d + 1), f i j k :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ range (d + 1), ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), f i j k := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem expand_term (d : ℕ) (a : Term)
    (hx : a.xDegree ≤ d) (hy : a.yDegree ≤ d) (hz : a.zDegree ≤ d) (x y z : ℝ) :
    gridEval d (a.affineCoefficient d) x y z =
      a.eval (-1 + (3/2)*x) (-1 + (3/2)*y) (-1 + (3/2)*z) := by
  unfold gridEval Term.eval
  rw [← expand_affine_pow d _ hx, ← expand_affine_pow d _ hy, ← expand_affine_pow d _ hz]
  simp only [Term.affineCoefficient, Rat.cast_mul, Rat.cast_intCast, mul_sum, sum_mul]
  rw [reverse_grid_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem expand_grid (d : ℕ) (p : List Term)
    (h : ∀ a ∈ p, a.xDegree ≤ d ∧ a.yDegree ≤ d ∧ a.zDegree ≤ d) (x y z : ℝ) :
    gridEval d (initialCoeff d p) x y z =
      evaluate p (-1 + (3/2)*x) (-1 + (3/2)*y) (-1 + (3/2)*z) := by
  induction p with
  | nil => simp [gridEval, initialCoeff, evaluate]
  | cons a p ih =>
    obtain ⟨hx, hy, hz⟩ := h a (by simp)
    have hs : gridEval d (initialCoeff d (a :: p)) x y z =
        gridEval d (a.affineCoefficient d) x y z + gridEval d (initialCoeff d p) x y z := by
      simp [gridEval, initialCoeff, add_mul, sum_add_distrib]
    rw [hs, expand_term d a hx hy hz, ih (fun b hb => h b (by simp [hb]))]
    rfl

end Kissing4Arithmetic

set_option autoImplicit false

namespace Kissing4Arithmetic
open Finset

def weightScale (d : ℕ) : ℕ := 2 ^ d * d.factorial

def affineWeight (d e i : ℕ) : ℤ :=
  (affineCoeff d e i * (weightScale d : ℚ)).num

def weights (d : ℕ) : Array (Array ℤ) :=
  Array.ofFn fun e : Fin (d+1) => Array.ofFn fun i : Fin (d+1) =>
    affineWeight d e.val i.val

def weight (ws : Array (Array ℤ)) (e i : ℕ) : ℤ :=
  ((ws[e]?).getD #[])[i]?.getD 0

theorem weight_weights (d e i : ℕ) (he : e ≤ d) (hi : i ≤ d) :
    weight (weights d) e i = affineWeight d e i := by
  simp [weight, weights, he, hi, getElem?_pos, Nat.lt_succ_iff]

private theorem weight_correct_two : ∀ e i : Fin 3,
    (affineWeight 2 e.val i.val : ℚ) = affineCoeff 2 e.val i.val * (weightScale 2 : ℚ) := by
  decide +kernel

private theorem weight_correct_fourteen : ∀ e i : Fin 15,
    (affineWeight 14 e.val i.val : ℚ) = affineCoeff 14 e.val i.val * (weightScale 14 : ℚ) := by
  decide +kernel

theorem weight_cast {d e i : ℕ} (hd : d = 2 ∨ d = 14) (he : e ≤ d) (hi : i ≤ d) :
    (weight (weights d) e i : ℝ) = (affineCoeff d e i : ℝ) * (weightScale d : ℝ) := by
  rw [weight_weights d e i he hi]
  have h : (affineWeight d e i : ℚ) = affineCoeff d e i * (weightScale d : ℚ) := by
    rcases hd with rfl | rfl
    · exact weight_correct_two ⟨e, Nat.lt_succ_of_le he⟩ ⟨i, Nat.lt_succ_of_le hi⟩
    · exact weight_correct_fourteen ⟨e, Nat.lt_succ_of_le he⟩ ⟨i, Nat.lt_succ_of_le hi⟩
  exact_mod_cast h

def weightedTerm (ws : Array (Array ℤ)) (a : Term) (i j k : ℕ) : ℤ :=
  a.coefficient * weight ws a.xDegree i * weight ws a.yDegree j * weight ws a.zDegree k

def grid (d : ℕ) (p : List Term) : Bernstein.IntTensor :=
  let ws := weights d
  Bernstein.tabulate d d d fun i j k => (p.map (fun a => weightedTerm ws a i j k)).sum

theorem grid_cast (d : ℕ) (hd : d = 2 ∨ d = 14) (p : List Term)
    (h : ∀ a ∈ p, a.xDegree ≤ d ∧ a.yDegree ≤ d ∧ a.zDegree ≤ d)
    (i j k : ℕ) (hi : i ≤ d) (hj : j ≤ d) (hk : k ≤ d) :
    (Bernstein.coefficient (grid d p) i j k : ℝ) =
    (weightScale d : ℝ)^3 * (initialCoeff d p i j k : ℝ) := by
  rw [grid, Bernstein.coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
  simp only [initialCoeff]
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := h a (by simp)
    have hp : ∀ a ∈ p, a.xDegree ≤ d ∧ a.yDegree ≤ d ∧ a.zDegree ≤ d :=
      fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Rat.cast_add]
    rw [ih hp]
    simp only [weightedTerm, Int.cast_mul, Term.affineCoefficient, Rat.cast_mul, Rat.cast_intCast]
    rw [weight_cast hd ha.1 hi, weight_cast hd ha.2.1 hj, weight_cast hd ha.2.2 hk]
    ring

theorem grid_sound (d : ℕ) (hd : d = 2 ∨ d = 14) (p : List Term)
    (h : ∀ a ∈ p, a.xDegree ≤ d ∧ a.yDegree ≤ d ∧ a.zDegree ≤ d) (x y z : ℝ) :
    Bernstein.intEval ⟨d,d,d⟩ (grid d p) x y z =
    (weightScale d : ℝ)^3 * evaluate p (-1 + (3/2)*x) (-1 + (3/2)*y) (-1 + (3/2)*z) := by
  rw [← expand_grid d p h]
  unfold Bernstein.intEval gridEval
  rw [Bernstein.tensorEval_eq_sum]
  simp only [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro j hj
  refine sum_congr rfl ?_
  intro k hk
  rw [grid_cast d hd p h i j k (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold basis Bernstein.basis
  ring

end Kissing4Arithmetic

set_option autoImplicit false

namespace Kissing4Arithmetic
open Finset

def integerRangeSum (d : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range (d+1)).map f).sum

theorem integerRangeSum_eq (d : ℕ) (f : ℕ → ℤ) :
    integerRangeSum d f = ∑ i ∈ range (d+1), f i := by
  rw [integerRangeSum, ← List.sum_toFinset]
  · rw [List.toFinset_range]
  · exact List.nodup_range

def separableX (d : ℕ) (ws : Array (Array ℤ)) (p : List Term) : Bernstein.IntTensor :=
  Bernstein.tabulate d d d fun i b c =>
    ((p.filter fun a => decide (a.yDegree = b ∧ a.zDegree = c)).map
      (fun a => a.coefficient * weight ws a.xDegree i)).sum

def separableY (d : ℕ) (ws : Array (Array ℤ)) (terms : Bernstein.IntTensor) : Bernstein.IntTensor :=
  Bernstein.tabulate d d d fun i j c =>
    integerRangeSum d fun b => Bernstein.coefficient terms i b c * weight ws b j

def separableZ (d : ℕ) (ws : Array (Array ℤ)) (terms : Bernstein.IntTensor) : Bernstein.IntTensor :=
  Bernstein.tabulate d d d fun i j k =>
    integerRangeSum d fun c => Bernstein.coefficient terms i j c * weight ws c k

def separableGrid (d : ℕ) (p : List Term) : Bernstein.IntTensor :=
  let ws := weights d
  separableZ d ws (separableY d ws (separableX d ws p))

private theorem sumMap_add (p : List Term) (f g : Term → ℤ) :
    (p.map fun a => f a + g a).sum = (p.map f).sum + (p.map g).sum := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sumMap_mul (p : List Term) (f : Term → ℤ) (g : ℤ) :
    (p.map fun a => f a * g).sum = (p.map f).sum * g := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih, add_mul]

private theorem range_sumMap (d : ℕ) (p : List Term) (f : ℕ → Term → ℤ) :
    (∑ i ∈ range (d + 1), (p.map (f i)).sum) = (p.map fun a => ∑ i ∈ range (d + 1), f i a).sum := by
  induction p with
  | nil => simp
  | cons a p ih => simp [sum_add_distrib, ih]

private theorem sumMap_filter (p : List Term) (b c : ℕ) (f : Term → ℤ) :
    ((p.filter fun a => decide (a.yDegree = b ∧ a.zDegree = c)).map f).sum =
      (p.map fun a => if a.yDegree = b ∧ a.zDegree = c then f a else 0).sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases h : a.yDegree = b ∧ a.zDegree = c <;>
      simp only [List.filter_cons, decide_eq_true_eq, h, and_self, if_false, if_true,
        List.map_cons, List.sum_cons, zero_add, ih]

theorem separableGrid_eval (d : ℕ) (p : List Term)
    (hp : ∀ a ∈ p, a.yDegree ≤ d ∧ a.zDegree ≤ d)
    (i j k : ℕ) (hi : i ≤ d) (hj : j ≤ d) (hk : k ≤ d) :
    Bernstein.coefficient (separableGrid d p) i j k =
      Bernstein.coefficient (grid d p) i j k := by
  let ws := weights d
  have hy (b : ℕ) (hb : b ≤ d) (c : ℕ) (hc : c ≤ d) :
      Bernstein.coefficient (separableX d ws p) i b c =
        (p.map fun a => if a.yDegree = b ∧ a.zDegree = c then a.coefficient * weight ws a.xDegree i else 0).sum := by
    rw [separableX, Bernstein.coefficient_tabulate _ _ _ _ _ _ _ hi hb hc, sumMap_filter]
  have hz (c : ℕ) (hc : c ≤ d) :
      Bernstein.coefficient (separableY d ws (separableX d ws p)) i j c =
        (p.map fun a => if a.zDegree = c then a.coefficient * weight ws a.xDegree i * weight ws a.yDegree j else 0).sum := by
    rw [separableY, Bernstein.coefficient_tabulate _ _ _ _ _ _ _ hi hj hc, integerRangeSum_eq]
    calc
      _ = ∑ b ∈ range (d+1),
          (p.map fun a => (if a.yDegree = b ∧ a.zDegree = c then a.coefficient *
            weight ws a.xDegree i else 0) * weight ws b j).sum := by
        refine sum_congr rfl ?_
        intro b hb
        rw [hy b (Nat.le_of_lt_succ (mem_range.mp hb)) c hc, sumMap_mul]
      _ = _ := by
        rw [range_sumMap]
        congr 1
        apply List.map_congr_left
        intro a ha
        by_cases h : a.zDegree = c
        · simp only [h, and_true, ite_true, ite_mul, zero_mul]
          simp only [show ∀ x : ℕ, a.yDegree = x ↔ x = a.yDegree from fun _ => eq_comm]
          rw [sum_ite_eq' _ _ _]
          simp [mem_range, (hp a ha).1]
        · simp [h]
  change Bernstein.coefficient (separableZ d ws (separableY d ws (separableX d ws p))) i j k = _
  rw [separableZ, Bernstein.coefficient_tabulate _ _ _ _ _ _ _ hi hj hk, integerRangeSum_eq]
  rw [grid, Bernstein.coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
  calc
    _ = ∑ c ∈ range (d+1), (p.map fun a =>
        (if a.zDegree = c then a.coefficient * weight ws a.xDegree i * weight ws a.yDegree j else 0) *
          weight ws c k).sum := by
        refine sum_congr rfl ?_
        intro c hc
        rw [hz c (Nat.le_of_lt_succ (mem_range.mp hc)), sumMap_mul]
    _ = _ := by
      rw [range_sumMap]
      congr 1
      apply List.map_congr_left
      intro a ha
      simp only [ite_mul, zero_mul]
      simp only [show ∀ x : ℕ, a.zDegree = x ↔ x = a.zDegree from fun _ => eq_comm]
      rw [sum_ite_eq' _ _ _]
      simp [weightedTerm, ws, mem_range, (hp a ha).2]

end Kissing4Arithmetic

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kissing4Arithmetic
open Finset

def scaleGrid (d : ℕ) (c : ℤ) (a : Bernstein.IntTensor) : Bernstein.IntTensor :=
  Bernstein.tabulate d d d fun i j k => c * Bernstein.coefficient a i j k

theorem eval_scale (d : ℕ) (c : ℤ) (a : Bernstein.IntTensor) (x y z : ℝ) :
    Bernstein.intEval ⟨d,d,d⟩ (scaleGrid d c a) x y z =
    c * Bernstein.intEval ⟨d,d,d⟩ a x y z := by
  simp only [Bernstein.intEval, Bernstein.tensorEval_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [scaleGrid, Bernstein.coefficient_tabulate _ _ _ _ _ _ _
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    (Nat.le_of_lt_succ (mem_range.mp hk)), Int.cast_mul]
  ring

theorem polynomial_grid_degrees :
    ∀ a ∈ reducedPolynomial, a.xDegree ≤ 14 ∧ a.yDegree ≤ 14 ∧ a.zDegree ≤ 14 := by
  intro a ha
  have h : reducedPolynomial.all (fun a => decide (a.xDegree ≤ 14 ∧ a.yDegree ≤ 14 ∧ a.zDegree ≤ 14)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

private def exactWeights : Array (Array ℤ) := #[#[1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800, 1428329123020800],
    #[-1428329123020800, -1275293859840000, -1122258596659200, -969223333478400, -816188070297600, -663152807116800, -510117543936000, -357082280755200, -204047017574400, -51011754393600, 102023508787200, 255058771968000, 408094035148800, 561129298329600, 714164561510400],
    #[1428329123020800, 1122258596659200, 851503900262400, 616065033830400, 415941997363200, 251134790860800, 121643414323200, 27467867750400, -31391848857600, -54935735500800, -43163792179200, 3923981107200, 86327584358400, 204047017574400, 357082280755200],
    #[-1428329123020800, -969223333478400, -616065033830400, -355610787840000, -174617159270400, -59840711884800, 1961990553600, 24034384281600, 19619905536000, 1961990553600, -15695924428800, -20110403174400, 1961990553600, 63764692992000, 178541140377600],
    #[1428329123020800, 816188070297600, 415941997363200, 174617159270400, 46463503564800, -7045329715200, -17212008038400, -8115506380800, 3388892774400, 7669599436800, 2318716108800, -7847962214400, -10790948044800, 12752938598400, 89270570188800],
    #[-1428329123020800, -663152807116800, -251134790860800, -59840711884800, 7045329715200, 15138540748800, 4771204300800, -3589550899200, -3923981107200, 758041804800, 3834799718400, 490497638400, -6866966937600, -3188234649600, 44635285094400],
    #[1428329123020800, 510117543936000, 121643414323200, -1961990553600, -17212008038400, -4771204300800, 3455778816000, 2653146316800, -1159358054400, -1961990553600, 847223193600, 2452488192000, -1961990553600, -6376469299200, 22317642547200],
    #[-1428329123020800, -357082280755200, -27467867750400, 24034384281600, 8115506380800, -3589550899200, -2653146316800, 1180259942400, 1326573158400, -897387724800, -1014438297600, 1502149017600, 858370867200, -5579410636800, 11158821273600],
    #[1428329123020800, 204047017574400, -31391848857600, -19619905536000, 3388892774400, 3923981107200, -1159358054400, -1326573158400, 863944704000, 596400537600, -1075750502400, 61312204800, 1900678348800, -3985293312000, 5579410636800],
    #[-1428329123020800, -51011754393600, 54935735500800, 1961990553600, -7669599436800, 758041804800, 1961990553600, -897387724800, -596400537600, 946158796800, -220166553600, -935011123200, 1961990553600, -2590440652800, 2789705318400],
    #[1428329123020800, -102023508787200, -43163792179200, 15695924428800, 2318716108800, -3834799718400, 847223193600, 1014438297600, -1075750502400, 220166553600, 725992243200, -1364196556800, 1624773427200, -1594117324800, 1394852659200],
    #[-1428329123020800, 255058771968000, -3923981107200, -20110403174400, 7847962214400, 490497638400, -2452488192000, 1502149017600, -61312204800, -935011123200, 1364196556800, -1389104640000, 1203252019200, -946507161600, 697426329600],
    #[1428329123020800, -408094035148800, 86327584358400, -1961990553600, -10790948044800, 6866966937600, -1961990553600, -858370867200, 1900678348800, -1961990553600, 1624773427200, -1203252019200, 831546777600, -547977830400, 348713164800],
    #[-1428329123020800, 561129298329600, -204047017574400, 63764692992000, -12752938598400, -3188234649600, 6376469299200, -5579410636800, 3985293312000, -2590440652800, 1594117324800, -946507161600, 547977830400, -311351040000, 174356582400],
    #[1428329123020800, -714164561510400, 357082280755200, -178541140377600, 89270570188800, -44635285094400, 22317642547200, -11158821273600, 5579410636800, -2789705318400, 1394852659200, -697426329600, 348713164800, -174356582400, 87178291200]]

private def gridAfterXPlane0 : Array (Array ℤ) := #[#[-5126325012307322811187200, -39010980073602684026880000, -56053226981518643036160000, 143777124123475779256320000, 295203191695559224197120000, 183047755506282764697600000, -272561438345663380193280000, 37464809048738333982720000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-39010980073602684026880000, -168582180127813832540160000, 192738116821906379243520000, 1055597998548489999482880000, -545855536115319507517440000, -1238150779345027328901120000, 761709448155112962785280000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-56053226981518643036160000, 192738116821906379243520000, 870988573967901775626240000, -1516104487717378593914880000, -2331451941471445214822400000, 1887114425819178593157120000, 205827980044129492008960000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[143777124123475779256320000, 1055597998548489999482880000, -1516104487717378593914880000, -5089977707289371895398400000, 5113313122643172246159360000, 209497320531737412894720000, 191479702945439888179200000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[295203191695559224197120000, -545855536115319507517440000, -2331451941471445214822400000, 5113313122643172246159360000, -1460501026079328216023040000, 1613997674999628536217600000, -410218892804745823518720000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[183047755506282764697600000, -1238150779345027328901120000, 1887114425819178593157120000, 209497320531737412894720000, 1613997674999628536217600000, -1284910633700419688202240000, 518431924401163877744640000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-272561438345663380193280000, 761709448155112962785280000, 205827980044129492008960000, 191479702945439888179200000, -410218892804745823518720000, 518431924401163877744640000, -55332247290430661591040000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[37464809048738333982720000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane1 : Array (Array ℤ) := #[#[-3837615061061806011187200, -26562329865115140096000000, -29612478858300437299200000, 107586269891328139591680000, 173886021725888556564480000, 55231308104073672130560000, -99886896337103408332800000, 11853264085097250816000000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-26562329865115140096000000, -101513658126560636436480000, 178087153219719313489920000, 613817111147294018764800000, -512034853922057921495040000, -555263735522129451417600000, 407893038384180740751360000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-29612478858300437299200000, 178087153219719313489920000, 498116941099666841272320000, -1159660014015445047705600000, -1237367547645658021232640000, 1007375299045365016166400000, 193787328557878251356160000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[107586269891328139591680000, 613817111147294018764800000, -1159660014015445047705600000, -2862662769744762435010560000, 3183343797436197387632640000, 210347240507215938846720000, 177777663508091271905280000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[173886021725888556564480000, -512034853922057921495040000, -1237367547645658021232640000, 3183343797436197387632640000, -818110418608789987000320000, 1339747512404045715210240000, -367110536310770714542080000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[55231308104073672130560000, -555263735522129451417600000, 1007375299045365016166400000, 210347240507215938846720000, 1339747512404045715210240000, -1059216754540855594844160000, 484155988878338744647680000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-99886896337103408332800000, 407893038384180740751360000, 193787328557878251356160000, 177777663508091271905280000, -367110536310770714542080000, 484155988878338744647680000, -57179468065843351388160000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[11853264085097250816000000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane2 : Array (Array ℤ) := #[#[-2826013654938400535347200, -18787466232808844820480000, -14782740519374668431360000, 78136874733637069701120000, 95405308315581378723840000, 18533679267458674851840000, -17537369638567217725440000, -11614506971926820290560000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-18787466232808844820480000, -57003065225984071434240000, 139578028126272812482560000, 309648810368288748994560000, -370076634691450070630400000, -196815164974964555120640000, 193176624625565344727040000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-14782740519374668431360000, 139578028126272812482560000, 240746582948567045898240000, -825322725348409123799040000, -581257308715358622842880000, 475604815611592861286400000, 181746677071627010703360000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[78136874733637069701120000, 309648810368288748994560000, -825322725348409123799040000, -1384140486080073805332480000, 1779383834166766636892160000, 208637339568957743431680000, 164075624070742655631360000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[95405308315581378723840000, -370076634691450070630400000, -581257308715358622842880000, 1779383834166766636892160000, -319613954329061590302720000, 1089996002003104007454720000, -324002179816795605565440000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[18533679267458674851840000, -196815164974964555120640000, 475604815611592861286400000, 208637339568957743431680000, 1089996002003104007454720000, -852876033088254828871680000, 449880053355513611550720000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-17537369638567217725440000, 193176624625565344727040000, 181746677071627010703360000, 164075624070742655631360000, -324002179816795605565440000, 449880053355513611550720000, -59026688841256041185280000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-11614506971926820290560000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane3 : Array (Array ℤ) := #[#[-2477066915898740912947200, -13094624810010036142080000, -5551669581215143034880000, 51661623887635120128000000, 48871657447470893629440000, 20744577273866394009600000, 13951911422394925056000000, -29104751474862114078720000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-13094624810010036142080000, -28324543223696216555520000, 94841151218223954001920000, 118359954481995228119040000, -208807678514999340564480000, -33727528047199046860800000, 74987575665812743127040000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-5551669581215143034880000, 94841151218223954001920000, 76523621743023449702400000, -530311470307153465835520000, -226216515160217478758400000, 181520722982136710430720000, 169706025585375770050560000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[51661623887635120128000000, 118359954481995228119040000, -530311470307153465835520000, -486977968181417473474560000, 808117715567338171269120000, 204367617716962826649600000, 150373584633394039357440000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[48871657447470893629440000, -208807678514999340564480000, -226216515160217478758400000, 808117715567338171269120000, 49673935079814133186560000, 864743143796803412951040000, -280893823322820496588800000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[20744577273866394009600000, -33727528047199046860800000, 181520722982136710430720000, 204367617716962826649600000, 864743143796803412951040000, -665888469342617390284800000, 415604117832688478453760000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[13951911422394925056000000, 74987575665812743127040000, 169706025585375770050560000, 150373584633394039357440000, -280893823322820496588800000, 415604117832688478453760000, -60873909616668730982400000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-29104751474862114078720000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane4 : Array (Array ℤ) := #[#[-2005552708779886195507200, -8511605724419543531520000, -319169968979175014400000, 28027879540832210780160000, 25599676228721592238080000, 33984852873295657697280000, 19815838426232169431040000, -40685770405015513989120000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-8511605724419543531520000, -10825951761679865610240000, 53775203293946912440320000, 13980005454634777313280000, -76428488097376197672960000, 22203807867373124321280000, 19569785653141249720320000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-319169968979175014400000, 53775203293946912440320000, -14859456378863580610560000, -286270533996950055813120000, -65797860151705573785600000, 39644858770478412595200000, 157665374099124529397760000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[28027879540832210780160000, 13980005454634777313280000, -286270533996950055813120000, -22600461019112099020800000, 184240234363074073067520000, 197538074951231188500480000, 136671545196045423083520000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[25599676228721592238080000, -76428488097376197672960000, -65797860151705573785600000, 184240234363074073067520000, 304438817937794342584320000, 663988937785143931699200000, -237785466828845387612160000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[33984852873295657697280000, 22203807867373124321280000, 39644858770478412595200000, 197538074951231188500480000, 663988937785143931699200000, -498254063303943279083520000, 381328182309863345356800000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[19815838426232169431040000, 19569785653141249720320000, 157665374099124529397760000, 136671545196045423083520000, -237785466828845387612160000, 381328182309863345356800000, -62721130392081420779520000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-40685770405015513989120000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane5 : Array (Array ℤ) := #[#[-1483685059630374597427200, -4857930580098881617920000, 1097556366788951408640000, 8720512642120422850560000, 18365091822783874990080000, 45824685157022468014080000, 15113094259599141765120000, -47938039316862719754240000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-4857930580098881617920000, -1256211784523057725440000, 20944335952933898158080000, -28543796050506484285440000, 8137574519073047838720000, 27643344621040891330560000, 1162607016804168499200000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[1097556366788951408640000, 20944335952933898158080000, -51699746597970705776640000, -99662337836726642933760000, -20253123591416520376320000, -13665799590738426593280000, 145624722612873288744960000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[8720512642120422850560000, -28543796050506484285440000, -99662337836726642933760000, 138708657352316465971200000, -169543506728159670435840000, 188148711271762828984320000, 122969505758696806809600000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[18365091822783874990080000, 8137574519073047838720000, -20253123591416520376320000, -169543506728159670435840000, 459366262564836197007360000, 487733383968125563699200000, -194677110334870278635520000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[45824685157022468014080000, 27643344621040891330560000, -13665799590738426593280000, 188148711271762828984320000, 487733383968125563699200000, -349972814972232495267840000, 347052246787038212259840000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[15113094259599141765120000, 1162607016804168499200000, 145624722612873288744960000, 122969505758696806809600000, -194677110334870278635520000, 347052246787038212259840000, -64568351167494110576640000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-47938039316862719754240000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane6 : Array (Array ℤ) := #[#[-848144858636420068147200, -2213216102722588508160000, -922625598708446330880000, -4600083265022110924800000, 20996468429342205542400000, 52658462465209026478080000, 7954879529294577008640000, -52511083422227434045440000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-2213216102722588508160000, 2763554212573249536000000, -2450893047525210193920000, -31676336613332547010560000, 45421257486815723520000000, 15834789583321442549760000, 1114387895714489303040000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-922625598708446330880000, -2450893047525210193920000, -50319870642807947919360000, 27839860641666827550720000, -32774856149388660572160000, -23188085179753955328000000, 133584071126622048092160000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[-4600083265022110924800000, -31676336613332547010560000, 27839860641666827550720000, 107807875794135176970240000, -322518094995793166991360000, 176199526678557748101120000, 109267466321348190535680000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[20996468429342205542400000, 45421257486815723520000000, -32774856149388660572160000, -322518094995793166991360000, 529141837280896855572480000, 335976482345748308951040000, -151568753840895169658880000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[52658462465209026478080000, 15834789583321442549760000, -23188085179753955328000000, 176199526678557748101120000, 335976482345748308951040000, -221044724347485038837760000, 312776311264213079162880000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[7954879529294577008640000, 1114387895714489303040000, 133584071126622048092160000, 109267466321348190535680000, -151568753840895169658880000, 312776311264213079162880000, -66415571942906800373760000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-52511083422227434045440000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane7 : Array (Array ℤ) := #[#[-550970483156296880947200, -623890923490754519040000, -5247494583280147537920000, -11027414580627556823040000, 28233185001803942952960000, 55054418276083947356160000, 2011758694466016706560000, -55434867169820056289280000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-623890923490754519040000, 3125085146014364467200000, -17028848758384540385280000, -14109616938811840266240000, 47110514942620520939520000, 3506951887040544768000000, 6930614076331634196480000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-5247494583280147537920000, -17028848758384540385280000, -25103922018175024496640000, 98959267994191785492480000, -65738063302427167948800000, -17801591915737586073600000, 121543419640370807439360000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[-11027414580627556823040000, -14109616938811840266240000, 98959267994191785492480000, -23302449916596203028480000, -335957807736552619376640000, 161690521171615945850880000, 95565426883999574261760000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[28233185001803942952960000, 47110514942620520939520000, -65738063302427167948800000, -335957807736552619376640000, 528451110405933477396480000, 208718232918012167454720000, -108460397346920060682240000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[55054418276083947356160000, 3506951887040544768000000, -17801591915737586073600000, 161690521171615945850880000, 208718232918012167454720000, -111469791429700909793280000, 278500375741387946065920000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[2011758694466016706560000, 6930614076331634196480000, 121543419640370807439360000, 95565426883999574261760000, -108460397346920060682240000, 278500375741387946065920000, -68262792718319490170880000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-55434867169820056289280000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane8 : Array (Array ℤ) := #[#[105773190923154869452800, 9618022904312954880000, -10164751424123302379520000, -10888364951034310656000000, 35781336391875998515200000, 54797082019362788474880000, -1598311380385930936320000, -56993458675706371768320000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[9618022904312954880000, 1474247516257902919680000, -24108412327605208350720000, 9937180319529015705600000, 29279729054043466629120000, -3433801350652184494080000, 11256655439810254602240000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-10164751424123302379520000, -24108412327605208350720000, 11466588766182317752320000, 120422855065354607001600000, -96941889372426149560320000, -13457624888833506017280000, 109502768154119566786560000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[-10888364951034310656000000, 9937180319529015705600000, 120422855065354607001600000, -181480097087025103503360000, -263126612254460325396480000, 144621694750937422233600000, 81863387446650957987840000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[35781336391875998515200000, 29279729054043466629120000, -96941889372426149560320000, -263126612254460325396480000, 471979650259903221596160000, 105958635684917139210240000, -65352040852944951705600000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[54797082019362788474880000, -3433801350652184494080000, -13457624888833506017280000, 144621694750937422233600000, 105958635684917139210240000, -21248016218880108134400000, 244224440218562812968960000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-1598311380385930936320000, 11256655439810254602240000, 109502768154119566786560000, 81863387446650957987840000, -65352040852944951705600000, 244224440218562812968960000, -70110013493732179968000000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-56993458675706371768320000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane9 : Array (Array ℤ) := #[#[685970587406682508492800, -76896989136657285120000, -13960357549548587089920000, -5835345729781847408640000, 40499220610776463441920000, 53340604756578029076480000, -2937707749070273249280000, -56968729360276724121600000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-76896989136657285120000, -691495209513312583680000, -25016838611639606968320000, 30932541794492035891200000, 7145058322912137707520000, -5424528832333055262720000, 10795116918411079188480000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-13960357549548587089920000, -25016838611639606968320000, 48776788966915968860160000, 102568657188940185600000000, -115851301564690747883520000, -16148150690206187520000000, 97462116667868326133760000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[-5835345729781847408640000, 30932541794492035891200000, 102568657188940185600000000, -312440976108506146406400000, -149278165860834677882880000, 124993047416522177249280000, 68161348009302341713920000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[40499220610776463441920000, 7145058322912137707520000, -115851301564690747883520000, -149278165860834677882880000, 374413025162763247288320000, 27697690646463224217600000, -22243684358969842728960000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[53340604756578029076480000, -5424528832333055262720000, -16148150690206187520000000, 124993047416522177249280000, 27697690646463224217600000, 49620601284977366138880000, 209948504695737679872000000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-2937707749070273249280000, 10795116918411079188480000, 97462116667868326133760000, 68161348009302341713920000, -22243684358969842728960000, 209948504695737679872000000, -71957234269144869765120000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-56968729360276724121600000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane10 : Array (Array ℤ) := #[#[478007650871451471052800, -585929528376674549760000, -15576425733781545615360000, 1386262009996170854400000, 40644074896628353597440000, 51391019670987624284160000, -2289559881501761863680000, -55061849147286159360000000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-585929528376674549760000, -2069410004491496325120000, -20823878109637001871360000, 43762393698475274403840000, -8654087854191877816320000, -5980138909419133992960000, 5157793961173812510720000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-15576425733781545615360000, -20823878109637001871360000, 78042498378419121684480000, 58953074388745503375360000, -119838774006259242762240000, -24874747742085898567680000, 85421465181617085480960000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[1386262009996170854400000, 43762393698475274403840000, 58953074388745503375360000, -380759130456601146163200000, -31655815874290164695040000, 102804579168370210897920000, 54459308571953725440000000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[40644074896628353597440000, -8654087854191877816320000, -119838774006259242762240000, -31655815874290164695040000, 250436803434470713589760000, -26064602197349577523200000, 20864672135005266247680000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[51391019670987624284160000, -5980138909419133992960000, -24874747742085898567680000, 102804579168370210897920000, -26064602197349577523200000, 101136061081871513026560000, 175672569172912546775040000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[-2289559881501761863680000, 5157793961173812510720000, 85421465181617085480960000, 54459308571953725440000000, 20864672135005266247680000, 175672569172912546775040000, -73804455044557559562240000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-55061849147286159360000000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane11 : Array (Array ℤ) := #[#[-505466258733872632627200, -1239613099235233873920000, -15023155372568423055360000, 7432755518281189662720000, 36111723277582617477120000, 49335497309731265740800000, 492202366903027630080000, -51300337580536029511680000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-1239613099235233873920000, -1741618479117285457920000, -12502163220370434293760000, 46974791175120806215680000, -14247448368452276060160000, -9641253436348123054080000, -4347767491147915591680000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-15023155372568423055360000, -12502163220370434293760000, 92274284104169937960960000, 5958171579313202135040000, -110425971784225153351680000, -34617556627814213222400000, 73380813695365844828160000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[7432755518281189662720000, 46974791175120806215680000, 5958171579313202135040000, -369866736691079109672960000, 60507400379262631280640000, 78056290006481523179520000, 40757269134605109166080000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[36111723277582617477120000, -14247448368452276060160000, -110425971784225153351680000, 60507400379262631280640000, 114736553394982779617280000, -55328242846521266012160000, 63973028628980375224320000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[49335497309731265740800000, -9641253436348123054080000, -34617556627814213222400000, 78056290006481523179520000, -55328242846521266012160000, 133298363171802332528640000, 141396633650087413678080000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[492202366903027630080000, -4347767491147915591680000, 73380813695365844828160000, 40757269134605109166080000, 63973028628980375224320000, 141396633650087413678080000, -75651675819970249359360000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-51300337580536029511680000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane12 : Array (Array ℤ) := #[#[-1558777504711524610867200, -1810050749910982656000000, -13219304517314796257280000, 9056230072582120243200000, 28600798320217553633280000, 48236655520903477985280000, 6426234016763160821760000, -46238431213767544012800000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-1810050749910982656000000, 490982132273731338240000, -1513858821884930949120000, 41539526709343286722560000, -13200183324339087605760000, -21135511649823290818560000, -15997106521889549844480000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-13219304517314796257280000, -1513858821884930949120000, 86241515328075214356480000, -37601021233334845440000000, -89525434984059340062720000, -39304230421889522073600000, 61340162209114604175360000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[9056230072582120243200000, 41539526709343286722560000, -37601021233334845440000000, -282054104455916236308480000, 105988755566617032130560000, 50748179930856114094080000, 27055229697256492892160000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[28600798320217553633280000, -13200183324339087605760000, -89525434984059340062720000, 105988755566617032130560000, -18002156635743395512320000, -60093231301051841249280000, 107081385122955484200960000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[48236655520903477985280000, -21135511649823290818560000, -39304230421889522073600000, 50748179930856114094080000, -60093231301051841249280000, 146107507554769824645120000, 107120698127262280581120000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[6426234016763160821760000, -15997106521889549844480000, 61340162209114604175360000, 27055229697256492892160000, 107081385122955484200960000, 107120698127262280581120000, -77498896595382939156480000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-46238431213767544012800000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane13 : Array (Array ℤ) := #[#[-1831385260123883451187200, -2040746671528252047360000, -10935690905485306920960000, 3935551950651421900800000, 21633199752761783746560000, 51109984028212680130560000, 17743656159737850101760000, -40758527629337756958720000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-2040746671528252047360000, 3631001195031342612480000, 9176422826132979056640000, 29122657595739089141760000, -15653020708131483156480000, -45752314073123452354560000, -28993078245016558632960000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-10935690905485306920960000, 9176422826132979056640000, 56436418085814048522240000, -50869208750963964641280000, -55682262727932106506240000, -34778885020012542689280000, 49299510722863363522560000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[3935551950651421900800000, 29122657595739089141760000, -50869208750963964641280000, -138469676479295917916160000, 91575832347270264913920000, 20880248941493983641600000, 13353190259907876618240000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[21633199752761783746560000, -15653020708131483156480000, -55682262727932106506240000, 91575832347270264913920000, -133093758337750652682240000, -40359567560941303234560000, 150189741616930593177600000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[51109984028212680130560000, -45752314073123452354560000, -34778885020012542689280000, 20880248941493983641600000, -40359567560941303234560000, 139563494230773989376000000, 72844762604437147484160000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[17743656159737850101760000, -28993078245016558632960000, 49299510722863363522560000, 13353190259907876618240000, 150189741616930593177600000, 72844762604437147484160000, -79346117370795628953600000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-40758527629337756958720000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterXPlane14 : Array (Array ℤ) := #[#[-287479791976962532147200, -1401266263701398814720000, -6516214224992802570240000, -8418433721894430474240000, 20362452652687927541760000, 64202443585895342407680000, 38227495789531496448000000, -35281466441248478330880000, -20403901199371248599040000, 39920944847615793561600000, 24387645957745472962560000, -11748890886907405271040000, -8829503282440977776640000, 1800164329621857239040000, 1678895187755846860800000],
    #[-1401266263701398814720000, 4863040107997900308480000, 13662442857264440279040000, 9875952465376019742720000, -35936276799442334515200000, -90931006445478000721920000, -44875480302403332341760000, 11624877853379615784960000, 0, 0, 0, 0, 0, 0, 0],
    #[-6516214224992802570240000, 13662442857264440279040000, 1038130036181505146880000, -11343530182393107578880000, -315797213035301437440000, -21771049469131830067200000, 37258859236612122869760000, 65383748484182153625600000, 0, 0, 0, 0, 0, 0, 0],
    #[-8418433721894430474240000, 9875952465376019742720000, -11343530182393107578880000, 20879971426391261184000000, 12066523373423461662720000, -11547502961604868177920000, -348849177440739655680000, -12577965133404705914880000, 0, 0, 0, 0, 0, 0, 0],
    #[20362452652687927541760000, -35936276799442334515200000, -315797213035301437440000, 12066523373423461662720000, -215852683391081832775680000, 3872748373810348032000000, 193298098110905702154240000, -13726706507863220551680000, 0, 0, 0, 0, 0, 0, 0],
    #[64202443585895342407680000, -90931006445478000721920000, -21771049469131830067200000, -11547502961604868177920000, 3872748373810348032000000, 113666323199814826721280000, 38568827081612014387200000, -56632436865670808862720000, 0, 0, 0, 0, 0, 0, 0],
    #[38227495789531496448000000, -44875480302403332341760000, 37258859236612122869760000, -348849177440739655680000, 193298098110905702154240000, 38568827081612014387200000, -81193338146208318750720000, 20701889790651358248960000, 0, 0, 0, 0, 0, 0, 0],
    #[-35281466441248478330880000, 11624877853379615784960000, 65383748484182153625600000, -12577965133404705914880000, -13726706507863220551680000, -56632436865670808862720000, 20701889790651358248960000, 38614589318384477798400000, 0, 0, 0, 0, 0, 0, 0],
    #[-20403901199371248599040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[39920944847615793561600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[24387645957745472962560000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-11748890886907405271040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-8829503282440977776640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1800164329621857239040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1678895187755846860800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def gridAfterX : Bernstein.IntTensor := #[gridAfterXPlane0, gridAfterXPlane1, gridAfterXPlane2, gridAfterXPlane3, gridAfterXPlane4, gridAfterXPlane5, gridAfterXPlane6, gridAfterXPlane7, gridAfterXPlane8, gridAfterXPlane9, gridAfterXPlane10, gridAfterXPlane11, gridAfterXPlane12, gridAfterXPlane13, gridAfterXPlane14]

private def gridAfterYPlane0 : Array (Array ℤ) := #[#[-566983228136698824138427323647797493760000, 1012815514510090046636828533494644736000000, -2770701996243848484939481809395122176000000, 11098011325757340851794337135427846144000000, -14389983450198340300660560490087317504000000, 9388104962774546509510551149589037056000000, -2891805945905299919134890883628924928000000, 183961186110943213341910503807516672000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-200963854203946186234110691189205237760000, 112435801041356617559541246326734848000000, -951641337576090502558019320591417344000000, 6227692232077457025197149150286708736000000, -8921389737792137164011785756948299776000000, 6209340623592312483042313055514918912000000, -2029538778954752519441442211079651328000000, 147379470553817958000375528891088896000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-55916911135501450478338518464342261760000, -176491354098995783981769435314651136000000, -41122532561620650881143212739657728000000, 2963362871383736537712267532777291776000000, -5163473525357915066506530354993561600000000, 4187433697751760088343063151280914432000000, -1494966037225280989862346511356002304000000, 113859769700685853888866943865192448000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-12213748213729455049796267475216629760000, -171408546806100766157522712158797824000000, 289989819940917381656586772197408768000000, 937940620826174472211902062942748672000000, -2655108466477924412930844356939612160000000, 2905926142996004235724293257268559872000000, -1170911311854616604716503343690678272000000, 88877944108388917701015969170718720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4090228885751212515484333409839349760000, -69385149730713104905478468215504896000000, 291601404887849374636262695486095360000000, -162358927214626140767061968683008000000000, -1044992453782754242178520254357962752000000, 2076921164270465604356056203361517568000000, -973116043214258829839000807443267584000000, 72336437496195628557778867873382400000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2565639242823249530441696009791733760000, 22736674703358268347287600262807552000000, 145360286095417546458668660372275200000000, -604542348977236462302653101230784512000000, -71130254402840554634032992579747840000000, 1510826145530165352202670419073826816000000, -843276792829691403512086186734649344000000, 61977810601425897643918052403707904000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1010423159719521836985594390238986240000, 61881861048451298826129439866224640000000, -25735508678233377547714958576320512000000, -613844368700044475686964795113734144000000, 457981960138203115053305853716201472000000, 1091052076519699694403952497792122880000000, -743167399105924026425774157248593920000000, 55445998524874876367831203728850944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[4769407192290827813301937760360202240000, 46050889789532548609737693654417408000000, -148629980397409007055842390373826560000000, -377308873207687157886292574418763776000000, 680372581417724154985549931514691584000000, 753266771331062513858335278058438656000000, -649698809398833839193828124740550656000000, 51269873048773438175066997833859072000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[5799142983852262987089765948708618240000, -4520539051393666914350632179597312000000, -191935796942935046047467541603811328000000, -46034401378201241403681519383347200000000, 695713420824929638004246154357768192000000, 468799175544484167764228984820203520000000, -550769380972780865950850264793612288000000, 49043691410023169145866034389975040000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[983278330535473889244218168432394240000, -62267945222302058144198874114293760000000, -157630644619321976839842364328509440000000, 263826451834178383914691591730626560000000, 578443847317836663832059108403445760000000, 231792058757454653875982973574053888000000, -441758443384971602556215833361645568000000, 49079013011443702507065562487586816000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-10016140406371802370407301031667957760000, -103187958018942367712432775078346752000000, -72258360758402676172847612757540864000000, 471224277145643579587877192054341632000000, 388802598055565556549461986932424704000000, 49700389307099300230805620330070016000000, -322515914837044927930587317639577600000000, 51802665553770232188706598311428096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-23270451998212449321205252755302645760000, -113628994092767916094276891708489728000000, 22830084797179029302344916486062080000000, 531437298783932128181828587509252096000000, 181669653735267192588064220585656320000000, -63267312008924857897000099676946432000000, -194700765034354517050743996800827392000000, 57175342071139040555682029635633152000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-31615400881457136918734048662923509760000, -92900060848349998179224330591797248000000, 82660691547250860791979565664698368000000, 438273588749012114422970070872358912000000, 13120570462975734422145970615615488000000, -90167342407843850058127801602539520000000, -59321117093421934128462482141872128000000, 64405410352798875444764302016249856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-26817684230660637409947225239070965760000, -51615022989631442610898798997667840000000, 71710545740787631044694323952091136000000, 227161607818402468202233189197938688000000, -55404340012321954860030347565858816000000, -13201614988324527950328106007396352000000, 85671218961965415500816193826062336000000, 72232516233786011637351281558814720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-648610482910797255683273404459253760000, -5689669774372645699667955604783104000000, -20663114447398173388330432651591680000000, -20960366377799380071863134715904000000000, 44586410127891059076438656739704832000000, 186136412816992855755919263654739968000000, 247878988575537296253797369798197248000000, 80055562237300831898268889138593792000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane1 : Array (Array ℤ) := #[#[-200963854203946186234110691189205237760000, 112435801041356617559541246326734848000000, -951641337576090502558019320591417344000000, 6227692232077457025197149150286708736000000, -8921389737792137164011785756948299776000000, 6209340623592312483042313055514918912000000, -2029538778954752519441442211079651328000000, 147379470553817958000375528891088896000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-67274510962018453234665803224983797760000, -149315709794149107104788937768435712000000, -188885705486333865042968446312120320000000, 3397886283662030260070397450022551552000000, -5311213329385121583126384828783525888000000, 3776782458757408243131615294171119616000000, -1274942785775074412285206491304034304000000, 110797754996692702658840553974661120000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-19890027722784744918516540162975989760000, -174757094108944780209386461883006976000000, 150535185143517408296527197621977088000000, 1534170322945544674389523170840281088000000, -2912791340244749991853339432546467840000000, 2313947797034299860752176232005632000000000, -826754013318279039256592485686706176000000, 77278054143560598547331968948764672000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-7769265860151026074184221237979381760000, -104820641538794036257287085485981696000000, 229201039184694622291051054941339648000000, 404938533544142770518674842287341568000000, -1372324886669942838498189367905878016000000, 1457886158500091781450905024370573312000000, -574311166544147753259955874099625984000000, 52296228551263662359480994254290944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4809861014984643582523949350398197760000, -22823852472866074112225166697168896000000, 168835329717814836764121233627283456000000, -183573578215283003574812423982415872000000, -426622374928137480092123217134616576000000, 960361513418925129719169257866002432000000, -438521560367166373439337569936474112000000, 35754721939070373216243892956954624000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1986582995837656016279919100963061760000, 30585647681664536756968504864800768000000, 56902570220427462994262239393873920000000, -393359555537074323550086242928427008000000, 114530732362364188431017212398010368000000, 659932166116228988470881459546095616000000, -365024043793515694887692218776158208000000, 25396095044300642302383077487280128000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1789136931055024453846539474032394240000, 44254198294333271150716421293473792000000, -48224156681212283206098038386851840000000, -359272193419216267793493804164579328000000, 384533806541612715258876767244386304000000, 458801434712061600398363827164413952000000, -318446815679523527017336242387812352000000, 18864282967749621026296228812423168000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3892619267832660510121694482126602240000, 25197859806062972327232630159310848000000, -113060481679521079136005183154159616000000, -192303010611100855931770558633476096000000, 474566991738083958107441315690053632000000, 304036423518709654962348723384877056000000, -277612924652052439117350997617278976000000, 14688157491648182833532022917431296000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3415901115319755825875648212358922240000, -10787501035550226299309416677113856000000, -125307910255494350916728044860211200000000, 18399569058426103700874956774572032000000, 446523584048899111192176771641376768000000, 172752184907713824772472476885057536000000, -231546245731297391623676619695063040000000, 12461975852897913804331059473547264000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-677741904561537950758219724630261760000, -46499134559695693755538424708726784000000, -90185930934520294608980565741797376000000, 204683886307805808100355857346199552000000, 344181242899483167945022941872259072000000, 60858567451488715114620033278410752000000, -176130726196467431627632119505747968000000, 12497297454318447165530587571159040000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8077792865740215819548142178412789760000, -68600677733905120205135214387658752000000, -26334138111479070077714733000032256000000, 319631127309365845593556912101654528000000, 202514426411953094658812363912773632000000, -25032952855294609618522001217945600000000, -111275693234825631148597304358862848000000, 15220949996644976847171623395000320000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-16148638124446464563883087199217909760000, -70713107463060673549130060198313984000000, 39180562771494825054416246774169600000000, 338784376200849124261015509471854592000000, 55050442611526990240684301862567936000000, -72945161489395358837346380443287552000000, -38440015914561446696592091801190400000000, 20593626514013785214147054719205376000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-20656850659104107109227707288529141760000, -54240715185207805734806396703080448000000, 77216599911208994023825456591011840000000, 262281199526943293240009287784202240000000, -60828491699754492743935932588097536000000, -68516417602590844249282760354562048000000, 41632085978030321349511213989494784000000, 27823694795673620103229327099822080000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-17002021014417585608851579201136885760000, -26849440323526020577769877065957376000000, 64735161910190384771891366631309312000000, 117800322935881607366626131245531136000000, -100734792572703190555222166646816768000000, 3969907270002759819525780437729280000000, 131110793696589791022407113689268224000000, 35650800676660756295816306642386944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[95160094309566768360371125475082240000, 1485099846189085098258230440624128000000, -4732661159334668321110574443266048000000, -35767039543813814384607767889444864000000, -12374259214763659109126893134151680000000, 162105160802044888031184784585654272000000, 237363209347477304179672002651488256000000, 43473846680175576556733914222166016000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane2 : Array (Array ℤ) := #[#[-55916911135501450478338518464342261760000, -176491354098995783981769435314651136000000, -41122532561620650881143212739657728000000, 2963362871383736537712267532777291776000000, -5163473525357915066506530354993561600000000, 4187433697751760088343063151280914432000000, -1494966037225280989862346511356002304000000, 113859769700685853888866943865192448000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-19890027722784744918516540162975989760000, -174757094108944780209386461883006976000000, 150535185143517408296527197621977088000000, 1534170322945544674389523170840281088000000, -2912791340244749991853339432546467840000000, 2313947797034299860752176232005632000000000, -826754013318279039256592485686706176000000, 77278054143560598547331968948764672000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-9165698983265714494941874530035957760000, -116099000414329420625107051484282880000000, 194793958611452779316394009431113728000000, 622082750579097027356699012483776512000000, -1485279634950266169791063248852746240000000, 1247637366920665425131805168724082688000000, -443662005635966686791728915508363264000000, 43758353290428494435823383922868224000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6485008913483881945223632615385333760000, -48655084071950189912327709146480640000000, 156669157927602386705398258515050496000000, 92850862570834667816256255842844672000000, -616633742022215838548562704458579968000000, 675164780543263949761715758763606016000000, -241543832960175363957567601332191232000000, 18776527698131558247972409228394496000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3912920864352871234743459655723253760000, 1864604197716300146857210797883392000000, 82961522783299947713207022127153152000000, -161498015927351272101088050303467520000000, -115863635588682497192910998395158528000000, 384936041236411166457818540503203840000000, -146472684748377243207102270585962496000000, 2235021085938269104735307931058176000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-522363586738159265984489107237109760000, 26154755489675558118660909293371392000000, 6364825663411137886223330155954176000000, -228294172051643702809011362967060480000000, 149581899376188773840178185144107008000000, 241412767532509395504897021129523200000000, -108029697487450176443994930306613248000000, -8123605808831461809125507538616320000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2536666875477459883853681868920586240000, 25897304243276894982669558689562624000000, -51921441874636627428717409370898432000000, -178493798889813609160769328566501376000000, 267456305611412458009425273830768640000000, 164009274903725545899364372357054464000000, -93697430485040081802863748348641280000000, -14655417885382483085212356213473280000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3220222200463422174535053729847050240000, 9032312261425229010408744910061568000000, -80609427613787802992063565325664256000000, -69670793329653060308337093035163648000000, 293023891782626488906132355215785984000000, 110172051054337254658406137039159296000000, -84211033638994957248108032648282112000000, -18831543361483921277976562108465152000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1982469650137560908016593072805642240000, -14200102339210298347148049842700288000000, -77305389565633722331775113900326912000000, 52178502232743752933067462266585088000000, 259938462179090152648973843014090752000000, 62238921568915328951866489596542976000000, -69719899725344699517005878083452928000000, -21057725000234190307177525552349184000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1272156883371061400225841753630965760000, -34364128806344207367687909352144896000000, -47592347117407012497162239245025280000000, 151928174649922403673654259523518464000000, 189594329723507281617000428942131200000000, 17675202721510654813235593189785600000000, -46612593745300906932820050469453824000000, -21022403398813656945977997454737408000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6246674027662457721787012727187701760000, -44996257617932377565842876126986240000000, -3747980221073422247433799162920960000000, 205623791570303987949501039010381824000000, 98852104123966014702426487391256576000000, -17715861748986263813904403437453312000000, -14857851871750844613647677230415872000000, -18298750856487127264336961630896128000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-11305637656256465380331606708594933760000, -43754242095092869606209260120702976000000, 37367155592100928983945249300676608000000, 201702190100785707593338549897789440000000, 6041646997286399264771100219801600000000, -34011083092144971937617186517942272000000, 24285557464280249397250685713514496000000, -12926074339118318897361530306691072000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-13899469724682346476649380782549237760000, -32464365321443183425660848936321024000000, 57716030588128874007988369537105920000000, 143040562909777227434256618007560192000000, -64855414206932890032077131053268992000000, -19216432422785772531176372296482816000000, 70337317806724338553907041303265280000000, -5696006057458484008279257926074368000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-11324307216926638064229067177863413760000, -15984349928207264369515005021782016000000, 43251090814650085340914815483248640000000, 49745402095743757284906791205863424000000, -81941221652277440318301318370295808000000, 40450028783906686057901666385002496000000, 125589601686649064257151423402213376000000, 2131099823528652184307721616490496000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[62047592016539263917612903683850240000, 200751695554430853889364638826496000000, -8695311090330480134229242677297152000000, -37408138853673190825222736877453312000000, -5152880102198322370533398289580032000000, 161638689384115108059713784879513600000000, 197173867873045345805431284021854208000000, 9954145827043472445225329196269568000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane3 : Array (Array ℤ) := #[#[-12213748213729455049796267475216629760000, -171408546806100766157522712158797824000000, 289989819940917381656586772197408768000000, 937940620826174472211902062942748672000000, -2655108466477924412930844356939612160000000, 2905926142996004235724293257268559872000000, -1170911311854616604716503343690678272000000, 88877944108388917701015969170718720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-7769265860151026074184221237979381760000, -104820641538794036257287085485981696000000, 229201039184694622291051054941339648000000, 404938533544142770518674842287341568000000, -1372324886669942838498189367905878016000000, 1457886158500091781450905024370573312000000, -574311166544147753259955874099625984000000, 52296228551263662359480994254290944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6485008913483881945223632615385333760000, -48655084071950189912327709146480640000000, 156669157927602386705398258515050496000000, 92850862570834667816256255842844672000000, -616633742022215838548562704458579968000000, 675164780543263949761715758763606016000000, -241543832960175363957567601332191232000000, 18776527698131558247972409228394496000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5142432588305036519517723649911029760000, -9223237898139884957038666881957888000000, 86751021270893390096005854192992256000000, -66174781743832697127213770911776768000000, -197405102516911978083453297965924352000000, 290142526034543819166787206754861056000000, -74978243706580946884606446538850304000000, -6205297894165377939878565466079232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2428792049646043456530409523521781760000, 12059556296199606454089621788688384000000, 27470745241430865389984852572372992000000, -122060773956781182537234635814862848000000, 18150752009643863488946596944543744000000, 124848699129875890809801053564829696000000, -5853462783823027803018951181467648000000, -22746804506358667083115666763415552000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[377219372879671141166175989520138240000, 17376259369488153440751694808875008000000, -16574498972957303714790076261072896000000, -112011428116173885641477543323238400000000, 117237487765314090910530134926688256000000, 67400626405201034767688669104963584000000, 12307085840523484572825516244992000000000, -33105431401128397996976482233090048000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2168724562408292930658493790410506240000, 11175811504153654221025960418869248000000, -42868911169522074467102706420940800000000, -64433251345372031652337102853505024000000, 152725631858830313015925858354855936000000, 52842289661441465092539568644685824000000, 9166482407494563386007041800667136000000, -39637243477679419273063330907947008000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1735672318636696236334954806761226240000, -1111128533143255639067755919966208000000, -50727766441412368878368678599458816000000, -1652936101375559264926341475074048000000, 153306637944104859242579088944136192000000, 47979653166563907352146131294355456000000, 2077475748256781996808366458929152000000, -43813368953780857465827536802938880000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[283968306002774190941232917894922240000, -14225720209563986355211016016494592000000, -41677465436647836978259335976058880000000, 58477469217323547788060569733431296000000, 132450494481463167889834899834667008000000, 39809982139889122425542119230799872000000, -234844669054692633386564305551360000000, -46039550592531126495028500246822912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2024512436226881533124069553875189760000, -24021091681779580238188910361968640000000, -20000998348623266851075068493037568000000, 101998771638546133583193576352776192000000, 96069267445088321308592835422846976000000, 27142449283815950309892540592029696000000, 5336338432345989940215728761208832000000, -46004228991110593133828972149211136000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5205352823733700656004253462833397760000, -28106441448644412995610521968312320000000, 7016109578477351206032739663872000000000, 119196787284959897713435689005088768000000, 48788969305969003203103546222313472000000, 15007326168128037695092398967750656000000, 18762879893947371500800798120476672000000, -43280576448784063452187936325369856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8369334297237509594283061259544821760000, -26112428760209321826506698137796608000000, 29604303245979099061892064542195712000000, 105798997668413528314131320137580544000000, -1267853880357846773522493962452992000000, 11451056272051413062431872412286976000000, 38986111921888432471867449478742016000000, -37907899931415255085212505001164800000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-9922727187150917647951825414662389760000, -19495190342427472113364115669385216000000, 37257885815348736326093804018860032000000, 64926268935141890866429709896384512000000, -39286425451978405948524021267038208000000, 26314506489231073063685464906530816000000, 65789621390327900140351992895635456000000, -30677831649755420196130232620548096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8139784893859060376627000540670197760000, -10796320996906274516154625007026176000000, 22177221957783629778629451677958144000000, 9710194386913223236719141778882560000000, -42248539355396093901845598119657472000000, 71591693900794743936982673195532288000000, 101587572107760939275219995421835264000000, -22850725768768284003543253077983232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-352391109970856941468283439950069760000, -2276155635058664272918858835165184000000, -15129811544621000686716211867680768000000, -33513379396810712589352351247106048000000, 20796532232342825099928354567487488000000, 162966284621671981715817711928344576000000, 153275779505809046615789965726973952000000, -15027679765253463742625645498204160000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane4 : Array (Array ℤ) := #[#[-4090228885751212515484333409839349760000, -69385149730713104905478468215504896000000, 291601404887849374636262695486095360000000, -162358927214626140767061968683008000000000, -1044992453782754242178520254357962752000000, 2076921164270465604356056203361517568000000, -973116043214258829839000807443267584000000, 72336437496195628557778867873382400000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4809861014984643582523949350398197760000, -22823852472866074112225166697168896000000, 168835329717814836764121233627283456000000, -183573578215283003574812423982415872000000, -426622374928137480092123217134616576000000, 960361513418925129719169257866002432000000, -438521560367166373439337569936474112000000, 35754721939070373216243892956954624000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3912920864352871234743459655723253760000, 1864604197716300146857210797883392000000, 82961522783299947713207022127153152000000, -161498015927351272101088050303467520000000, -115863635588682497192910998395158528000000, 384936041236411166457818540503203840000000, -146472684748377243207102270585962496000000, 2235021085938269104735307931058176000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2428792049646043456530409523521781760000, 12059556296199606454089621788688384000000, 27470745241430865389984852572372992000000, -122060773956781182537234635814862848000000, 18150752009643863488946596944543744000000, 124848699129875890809801053564829696000000, -5853462783823027803018951181467648000000, -22746804506358667083115666763415552000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-375577905577783346770101738940661760000, 12967659245882166733442444320309248000000, -5500487171334146561503903183011840000000, -79005087101028193849494287935340544000000, 62209864880508065530887550279876608000000, 32733359828346735249797824175407104000000, 46931166983051393702013032781053952000000, -39288311118551956226352768060751872000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1117767552833970150382147882702602240000, 8429634527007027833211706876624896000000, -22641369778388592774013698195849216000000, -38692439883671472616321122652127232000000, 68790078387084007202603944479031296000000, 18115451787868432068164967563526144000000, 54415493103974055782916951348609024000000, -49646938013321687140213583530426368000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1609173691851698045028906911913738240000, 1392174560739508925766921917300736000000, -28563718456371485616058177614249984000000, -3688648578151743391201856738820096000000, 65052585443652326528907987136806912000000, 30087292114765139124253712147546112000000, 43408235368662822860471144495972352000000, -56178750089872708416300432205283328000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[491564510951927000149555780245258240000, -5872331731043007080188462466334720000000, -26059390766148957436563602697879552000000, 24778083604442445867594397815668736000000, 60975617638216158512387909203525632000000, 43794414812390811530616929362378752000000, 29350041337298839619640402106122240000000, -60354875565974146609064638100275200000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-758637564640057035225656356251893760000, -11715590249502349919402978281783296000000, -17053286504761752936311426515992576000000, 45397698488610993758912837855477760000000, 56523760105424619697423906271920128000000, 50330191156535983024459711153963008000000, 19840482722182336720470710006317056000000, -62581057204724415638265601544159232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2088205600913773394529356535834869760000, -15150047485485217946468406257516544000000, -3786995461716609007269116161032192000000, 56307962393772001250831872271843328000000, 47756751979095295257134289804853248000000, 49636039004659120782691538068045824000000, 17481759078096613375811792519823360000000, -62545735603303882277066073446547456000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3905671750944601210660765531121909760000, -15889728288416525513375382862036992000000, 10231839837000470619091683684384768000000, 55483853404755963801579925071200256000000, 31780164253627003784822015586729984000000, 46004517844110717436937580859883520000000, 22186316260906018270131881993306112000000, -59822083060977352595425037622706176000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5844984497759042082763919861754101760000, -14312603196793753552792331225137152000000, 19979378613811038573390550989275136000000, 41897216778535350247825838985707520000000, 10440346883594114971491756681461760000000, 45782606384518284044866678551478272000000, 33095587113913750293689145759891456000000, -54449406543608544228449606298501120000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6834846666082008897216623645829365760000, -11261822889635615171626701466632192000000, 19829585769953117558748155587067904000000, 17357248812260518918918580314570752000000, -7333963049186304648992311820156928000000, 56872459499500407774193535862964224000000, 50257061841505300566324200997912576000000, -47219338261948709339367333917884416000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5645738791664949602083226146056437760000, -7603157318238348059427505937842176000000, 6097317478034197228911502521532416000000, -11057630502327078564348054315466752000000, -4640980271823242705537848980799488000000, 89626941322878038055712682944757760000000, 76206895529603357225138147945349120000000, -39392232380961573146780354375319552000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-241927642178425204552751401150709760000, -3455977077592945516188134881099776000000, -18324579346649693107004545311965184000000, -28065955713033455347870028582092800000000, 42736234469534886435325362158174208000000, 158737231304551164961721740337086464000000, 117605260272459994450320551929970688000000, -31569186377446752885862746795540480000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane5 : Array (Array ℤ) := #[#[-2565639242823249530441696009791733760000, 22736674703358268347287600262807552000000, 145360286095417546458668660372275200000000, -604542348977236462302653101230784512000000, -71130254402840554634032992579747840000000, 1510826145530165352202670419073826816000000, -843276792829691403512086186734649344000000, 61977810601425897643918052403707904000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1986582995837656016279919100963061760000, 30585647681664536756968504864800768000000, 56902570220427462994262239393873920000000, -393359555537074323550086242928427008000000, 114530732362364188431017212398010368000000, 659932166116228988470881459546095616000000, -365024043793515694887692218776158208000000, 25396095044300642302383077487280128000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-522363586738159265984489107237109760000, 26154755489675558118660909293371392000000, 6364825663411137886223330155954176000000, -228294172051643702809011362967060480000000, 149581899376188773840178185144107008000000, 241412767532509395504897021129523200000000, -108029697487450176443994930306613248000000, -8123605808831461809125507538616320000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[377219372879671141166175989520138240000, 17376259369488153440751694808875008000000, -16574498972957303714790076261072896000000, -112011428116173885641477543323238400000000, 117237487765314090910530134926688256000000, 67400626405201034767688669104963584000000, 12307085840523484572825516244992000000000, -33105431401128397996976482233090048000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1117767552833970150382147882702602240000, 8429634527007027833211706876624896000000, -22641369778388592774013698195849216000000, -38692439883671472616321122652127232000000, 68790078387084007202603944479031296000000, 18115451787868432068164967563526144000000, 54415493103974055782916951348609024000000, -49646938013321687140213583530426368000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1230055195673139411029256327911178240000, 1176142027945811955912399466266624000000, -20335057189231356988056015558672384000000, 1556778930906788731834329225756672000000, 31019582198366636573525731184738304000000, 22243167853225494331383659643273216000000, 56887525373932514850495283593216000000000, -60005564908091418054074399000100864000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[809224890253893288591688307300106240000, -3841166919603043252166368325271552000000, -14987702969747267532107022134673408000000, 19439538067797087866587346079055872000000, 13068091849527639800739578549108736000000, 41343095989644961975543056505503744000000, 43677541988798617474037106868224000000000, -66537376984642439330161247674957824000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-497649600522452321838071392512245760000, -6749351855382830367396368832528384000000, -9049632303786299279975772875390976000000, 24256484085958501595352909949698048000000, 12682986332806832957878605239549952000000, 57880433107566160652110177977237504000000, 28314089237768079663189259966218240000000, -70713502460743877522925453569949696000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1257187703049804744636735424309493760000, -7966726689324919604187861067235328000000, -3135478780240111838055821016563712000000, 22657966398060761255117506455011328000000, 21730680514389378724354538977886208000000, 66481322960969216105443187786514432000000, 17271221077306195776659769067044864000000, -72939684099494146552126417013833728000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1675673433019153371096942680746229760000, -8010583615392175070462250156294144000000, 2633809944348441265682360140038144000000, 18271316302000787196930591396200448000000, 30883411379462835810235962567426048000000, 68007817289083895908265666317123584000000, 12646519340193713795354603563253760000000, -72904362498073613190926888916221952000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2513615396978228751604263054747893760000, -7408834876266764960469536477282304000000, 7458018022641667896572875942920192000000, 12113599334018941027708169361555456000000, 33381452819551341677985399337648128000000, 66050023583501241829350263809376256000000, 14293020896670789305024675686907904000000, -70180709955747083509285853092380672000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3733688959022234533387880575543541760000, -6632909938235677489509539996762112000000, 9318691049451249790910734767489024000000, 3700401268485946067924185012764672000000, 27773150791418203742625405289365504000000, 65432736285856156589769276933537792000000, 21552259227204839662687514397769728000000, -64808033438378275142310421768175616000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4514217289990024647840050850834677760000, -5969245635627254375115885316669440000000, 5539081667392304855283903215173632000000, -7238791910568573516234572257296384000000, 19535170676828174231903835223228416000000, 72333848221249108764069691662532608000000, 34735627866408119821088043992875008000000, -57577965156718440253228149387558912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3851765483351088946216299235387637760000, -5246706844152053669261732934057984000000, -5092056638130708053518002702778368000000, -18528059741114984447674349606928384000000, 21475348672460683888028450134425600000000, 95611839072575119582730235370536960000000, 56501273177630841285462897897504768000000, -49750859275731304060641169844994048000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-131717127253520952796756680911093760000, -3337275242501353746146242219474944000000, -18167895337984249209117485234651136000000, -22884798392899016481585397279752192000000, 52820539039265309692541033156444160000000, 148939637700928195392257981084073984000000, 93273723917755655676872698097565696000000, -41927813272216483799723562265214976000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane6 : Array (Array ℤ) := #[#[1010423159719521836985594390238986240000, 61881861048451298826129439866224640000000, -25735508678233377547714958576320512000000, -613844368700044475686964795113734144000000, 457981960138203115053305853716201472000000, 1091052076519699694403952497792122880000000, -743167399105924026425774157248593920000000, 55445998524874876367831203728850944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1789136931055024453846539474032394240000, 44254198294333271150716421293473792000000, -48224156681212283206098038386851840000000, -359272193419216267793493804164579328000000, 384533806541612715258876767244386304000000, 458801434712061600398363827164413952000000, -318446815679523527017336242387812352000000, 18864282967749621026296228812423168000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2536666875477459883853681868920586240000, 25897304243276894982669558689562624000000, -51921441874636627428717409370898432000000, -178493798889813609160769328566501376000000, 267456305611412458009425273830768640000000, 164009274903725545899364372357054464000000, -93697430485040081802863748348641280000000, -14655417885382483085212356213473280000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2168724562408292930658493790410506240000, 11175811504153654221025960418869248000000, -42868911169522074467102706420940800000000, -64433251345372031652337102853505024000000, 152725631858830313015925858354855936000000, 52842289661441465092539568644685824000000, 9166482407494563386007041800667136000000, -39637243477679419273063330907947008000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1609173691851698045028906911913738240000, 1392174560739508925766921917300736000000, -28563718456371485616058177614249984000000, -3688648578151743391201856738820096000000, 65052585443652326528907987136806912000000, 30087292114765139124253712147546112000000, 43408235368662822860471144495972352000000, -56178750089872708416300432205283328000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[809224890253893288591688307300106240000, -3841166919603043252166368325271552000000, -14987702969747267532107022134673408000000, 19439538067797087866587346079055872000000, 13068091849527639800739578549108736000000, 41343095989644961975543056505503744000000, 43677541988798617474037106868224000000000, -66537376984642439330161247674957824000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[70703320076218022918061287528202240000, -5664453630751321057289616456941568000000, -5392378452678067370804166493470720000000, 19989119235320248729875290492239872000000, -5791886082227604289152893891641344000000, 59054695933148895375038365216800768000000, 31074401154983594202879776721469440000000, -73069189061193460606248096349814784000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-980186429013622360977536571943157760000, -5385438585510540836983690135339008000000, -374900904277822084016573887021056000000, 10356400949667542000438014629642240000000, -799631931036191264557498669989888000000, 71987044934499776507274462568120320000000, 17215257885428040381328041757900800000000, -77245314537294898799012302244806656000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1102670516558836690982453787764981760000, -4163723045516936774453350084116480000000, 1219917306044830781729818470776832000000, -793483804106053210304862738186240000000, 16055236541615673443327023628943360000000, 77735725647587142272744326082592768000000, 7448648380762314066751968509952000000000, -79471496176045167828213265688690688000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-774469044917609430038499783616757760000, -2881933982709231951795431839629312000000, 1036479174408773444737439203590144000000, -8815564996775172617327191347167232000000, 33463267477226586699342264548720640000000, 77871812420123733856055263412355072000000, 3367536751764612008113771439456256000000, -79436174574624634467013737591078912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1008871938942045060625454906222837760000, -2121080631721772047735463193083904000000, 49092864936252064359604977401856000000, -12662786638543858692207014452396032000000, 43501654680992158757038453602385920000000, 75318220834614845358544716602277888000000, 4765550883050896692447042663874560000000, -76712522032298104785372701767237632000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1933139179297603692580936397629685760000, -2157427692552633474591702833430528000000, -2028588204495662607140869782896640000000, -13841958705539402928935269017059328000000, 43552088887472488422130233007669248000000, 73554841566308680251713236651474944000000, 11184324892252803943528672769605632000000, -71339845514929296418397270443032576000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2792900210789735952413834593708277760000, -2898222742860017759025585696276480000000, -6300442776606005438196070502891520000000, -14837349584129287986746760389197824000000, 37332372360506177468310068599455744000000, 77249755363295879407832171299209216000000, 23199155644209352547007893172387840000000, -64109777233269461529314998062415872000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2638644813875416007085404108630261760000, -3673615419240243971137560524095488000000, -12746144452541245338099482231832576000000, -17091358707990279251397710777942016000000, 34944188656662159486989464202379264000000, 93913825953926384464083608961810432000000, 43590180779698277376256870484803584000000, -56282671352282325336728018519851008000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-105692932822082045500525299640565760000, -2802105926840651006467305143009280000000, -16315877456565019224833686417440768000000, -18631709062858715356314180840849408000000, 51839419381520618352538146746400768000000, 136175967686711800276590121747218432000000, 78546285718232807493207283350896640000000, -48459625348767505075810410940071936000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane7 : Array (Array ℤ) := #[#[4769407192290827813301937760360202240000, 46050889789532548609737693654417408000000, -148629980397409007055842390373826560000000, -377308873207687157886292574418763776000000, 680372581417724154985549931514691584000000, 753266771331062513858335278058438656000000, -649698809398833839193828124740550656000000, 51269873048773438175066997833859072000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3892619267832660510121694482126602240000, 25197859806062972327232630159310848000000, -113060481679521079136005183154159616000000, -192303010611100855931770558633476096000000, 474566991738083958107441315690053632000000, 304036423518709654962348723384877056000000, -277612924652052439117350997617278976000000, 14688157491648182833532022917431296000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3220222200463422174535053729847050240000, 9032312261425229010408744910061568000000, -80609427613787802992063565325664256000000, -69670793329653060308337093035163648000000, 293023891782626488906132355215785984000000, 110172051054337254658406137039159296000000, -84211033638994957248108032648282112000000, -18831543361483921277976562108465152000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1735672318636696236334954806761226240000, -1111128533143255639067755919966208000000, -50727766441412368878368678599458816000000, -1652936101375559264926341475074048000000, 153306637944104859242579088944136192000000, 47979653166563907352146131294355456000000, 2077475748256781996808366458929152000000, -43813368953780857465827536802938880000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[491564510951927000149555780245258240000, -5872331731043007080188462466334720000000, -26059390766148957436563602697879552000000, 24778083604442445867594397815668736000000, 60975617638216158512387909203525632000000, 43794414812390811530616929362378752000000, 29350041337298839619640402106122240000000, -60354875565974146609064638100275200000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-497649600522452321838071392512245760000, -6749351855382830367396368832528384000000, -9049632303786299279975772875390976000000, 24256484085958501595352909949698048000000, 12682986332806832957878605239549952000000, 57880433107566160652110177977237504000000, 28314089237768079663189259966218240000000, -70713502460743877522925453569949696000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-980186429013622360977536571943157760000, -5385438585510540836983690135339008000000, -374900904277822084016573887021056000000, 10356400949667542000438014629642240000000, -799631931036191264557498669989888000000, 71987044934499776507274462568120320000000, 17215257885428040381328041757900800000000, -77245314537294898799012302244806656000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1483064172658029920548876896184565760000, -3176701984357408849652874441916416000000, 1271464370103607476312794757857280000000, -6169567981450042241521048394661888000000, 8281911303282633919765856856834048000000, 80159052532896148807866067948929024000000, 5757891027503580433067684092968960000000, -81421440013396336991776508139798528000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-974708400856524008300098784864501760000, -1117770725949630393799795103760384000000, -1497935672791660399289912581423104000000, -18335934067451955106586098969608192000000, 27265091900603914626488695617748992000000, 82398143878274044759494527450873856000000, -1834992891209878425559706143555584000000, -83647621652146606020977471583682560000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-134497933614973871661183777122549760000, 197219117559864645921891007070208000000, -5868038895328012291443680014761984000000, -23143445233558216271976660593541120000000, 45311655106509320434869231660564480000000, 80772804653540852374720503424745472000000, -4475047481936690677535669420556288000000, -83612300050726072659777943486070784000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-110801189424212944730470162901237760000, 500967169985954750196233854255104000000, -9886215776581142086503478258040832000000, -21161209009805101511196068196384768000000, 55191088328868434292024058922926080000000, 77574018618789821282863542039478272000000, -2428053845685086934543933735174144000000, -80888647508399542978136907662229504000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1065605175910659070611682378918133760000, -210653833021092247758656319258624000000, -13023646548371245713482163406503936000000, -15561250903157851976241338954809344000000, 54509016557727722080314271960399872000000, 75114053184488364792877245303619584000000, 4047722772340787093951753125625856000000, -75515970991030734611161476338024448000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2191202451290061165831573655529717760000, -1649603865688311253952377965772800000000, -15768249304210847433574121182593024000000, -10694947777011201908321105454563328000000, 46282912252832897029447685045747712000000, 76765626993225586965649403236319232000000, 15791482567206714026504929696284672000000, -68285902709370899722079203957407744000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2475818851467813288385017890482421760000, -3031362230766316888901115130675200000000, -17784226864545265023379751496056832000000, -10300775913006774318505910511599616000000, 38767511528075954154867316922253312000000, 88838756315187198452084629114454016000000, 35705354457117952104623295776686080000000, -60458796828383763529492224414842880000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-650359982914087541222817260120309760000, -2612632534462477150982607778873344000000, -14173300181663721192929888154157056000000, -15432813430096394179735162963623936000000, 44432328462158149903996308493959168000000, 122892577062525984853327040722501632000000, 69742580524218307831109586669010944000000, -52635750824868943268574616835063808000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane8 : Array (Array ℤ) := #[#[5799142983852262987089765948708618240000, -4520539051393666914350632179597312000000, -191935796942935046047467541603811328000000, -46034401378201241403681519383347200000000, 695713420824929638004246154357768192000000, 468799175544484167764228984820203520000000, -550769380972780865950850264793612288000000, 49043691410023169145866034389975040000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[3415901115319755825875648212358922240000, -10787501035550226299309416677113856000000, -125307910255494350916728044860211200000000, 18399569058426103700874956774572032000000, 446523584048899111192176771641376768000000, 172752184907713824772472476885057536000000, -231546245731297391623676619695063040000000, 12461975852897913804331059473547264000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1982469650137560908016593072805642240000, -14200102339210298347148049842700288000000, -77305389565633722331775113900326912000000, 52178502232743752933067462266585088000000, 259938462179090152648973843014090752000000, 62238921568915328951866489596542976000000, -69719899725344699517005878083452928000000, -21057725000234190307177525552349184000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[283968306002774190941232917894922240000, -14225720209563986355211016016494592000000, -41677465436647836978259335976058880000000, 58477469217323547788060569733431296000000, 132450494481463167889834899834667008000000, 39809982139889122425542119230799872000000, -234844669054692633386564305551360000000, -46039550592531126495028500246822912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-758637564640057035225656356251893760000, -11715590249502349919402978281783296000000, -17053286504761752936311426515992576000000, 45397698488610993758912837855477760000000, 56523760105424619697423906271920128000000, 50330191156535983024459711153963008000000, 19840482722182336720470710006317056000000, -62581057204724415638265601544159232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1257187703049804744636735424309493760000, -7966726689324919604187861067235328000000, -3135478780240111838055821016563712000000, 22657966398060761255117506455011328000000, 21730680514389378724354538977886208000000, 66481322960969216105443187786514432000000, 17271221077306195776659769067044864000000, -72939684099494146552126417013833728000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1102670516558836690982453787764981760000, -4163723045516936774453350084116480000000, 1219917306044830781729818470776832000000, -793483804106053210304862738186240000000, 16055236541615673443327023628943360000000, 77735725647587142272744326082592768000000, 7448648380762314066751968509952000000000, -79471496176045167828213265688690688000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-974708400856524008300098784864501760000, -1117770725949630393799795103760384000000, -1497935672791660399289912581423104000000, -18335934067451955106586098969608192000000, 27265091900603914626488695617748992000000, 82398143878274044759494527450873856000000, -1834992891209878425559706143555584000000, -83647621652146606020977471583682560000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[19869464688479602079746197018378240000, 779766859143157406187498919428096000000, -7912568027266509251256781369245696000000, -26491534437109418785286788302766080000000, 44255014979350669535588452178853888000000, 82313037371897740225401623043637248000000, -7482202049649896245581107655868416000000, -85873803290896875050178435027566592000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1107815525190282426153601358616330240000, 1471887121058685181123606874161152000000, -14709679934741387168810737059495936000000, -25088436421732642736093591733534720000000, 58263990747749061004495263230853120000000, 79834691873271936727049257340633088000000, -8909250427784645108237531426586624000000, -85838481689476341688978906929954816000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1116980419105372750577370359125770240000, 1101250492036053648907959162372096000000, -19613267301606129605324024039079936000000, -16861156508543742739761814887727104000000, 63868414607426866595650908217933824000000, 76657419406751542617156392954363904000000, -6441328112246548723930025567453184000000, -83114829147149812007337871106113536000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-58627333674446402626837209164021760000, -91085559169337019852027492040704000000, -21923464287811017505776683949490176000000, -6577609500402432459627528613527552000000, 59653760013313593012027106233679872000000, 74103144619629090129154479583395840000000, -136599711075534335362976238796800000000, -77742152629781003640362439781908480000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1492786719761162360478371885623541760000, -1750838254900925900636649601105920000000, -22151170277125930979372541344219136000000, 217748650171758986886460219588608000000, 48467111696227800946157206709993472000000, 74463674020500437403439830040313856000000, 11108038301020944508921462212526080000000, -70512084348121168751280167401291776000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2047980358318045037866100578855157760000, -3196914538759037807587932342583296000000, -20284529076504382552994767806922752000000, -1244771164904317064653511596179456000000, 37152956315775955547812607953993728000000, 82994944917767912711658746280935424000000, 30316706119675669418566522773700608000000, -62684978467134032558693187858726912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-426542232576684136371185145096437760000, -2926406967655149384420946366955520000000, -12222328127930437346600119368155136000000, -13203772061991868981458532753735680000000, 35674622372854077691894070815752192000000, 110160550863449064635382938361397248000000, 63207002489663024337245997405044736000000, -54861932463619212297775580278947840000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane9 : Array (Array ℤ) := #[#[983278330535473889244218168432394240000, -62267945222302058144198874114293760000000, -157630644619321976839842364328509440000000, 263826451834178383914691591730626560000000, 578443847317836663832059108403445760000000, 231792058757454653875982973574053888000000, -441758443384971602556215833361645568000000, 49079013011443702507065562487586816000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-677741904561537950758219724630261760000, -46499134559695693755538424708726784000000, -90185930934520294608980565741797376000000, 204683886307805808100355857346199552000000, 344181242899483167945022941872259072000000, 60858567451488715114620033278410752000000, -176130726196467431627632119505747968000000, 12497297454318447165530587571159040000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1272156883371061400225841753630965760000, -34364128806344207367687909352144896000000, -47592347117407012497162239245025280000000, 151928174649922403673654259523518464000000, 189594329723507281617000428942131200000000, 17675202721510654813235593189785600000000, -46612593745300906932820050469453824000000, -21022403398813656945977997454737408000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2024512436226881533124069553875189760000, -24021091681779580238188910361968640000000, -20000998348623266851075068493037568000000, 101998771638546133583193576352776192000000, 96069267445088321308592835422846976000000, 27142449283815950309892540592029696000000, 5336338432345989940215728761208832000000, -46004228991110593133828972149211136000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2088205600913773394529356535834869760000, -15150047485485217946468406257516544000000, -3786995461716609007269116161032192000000, 56307962393772001250831872271843328000000, 47756751979095295257134289804853248000000, 49636039004659120782691538068045824000000, 17481759078096613375811792519823360000000, -62545735603303882277066073446547456000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1675673433019153371096942680746229760000, -8010583615392175070462250156294144000000, 2633809944348441265682360140038144000000, 18271316302000787196930591396200448000000, 30883411379462835810235962567426048000000, 68007817289083895908265666317123584000000, 12646519340193713795354603563253760000000, -72904362498073613190926888916221952000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-774469044917609430038499783616757760000, -2881933982709231951795431839629312000000, 1036479174408773444737439203590144000000, -8815564996775172617327191347167232000000, 33463267477226586699342264548720640000000, 77871812420123733856055263412355072000000, 3367536751764612008113771439456256000000, -79436174574624634467013737591078912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-134497933614973871661183777122549760000, 197219117559864645921891007070208000000, -5868038895328012291443680014761984000000, -23143445233558216271976660593541120000000, 45311655106509320434869231660564480000000, 80772804653540852374720503424745472000000, -4475047481936690677535669420556288000000, -83612300050726072659777943486070784000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1107815525190282426153601358616330240000, 1471887121058685181123606874161152000000, -14709679934741387168810737059495936000000, -25088436421732642736093591733534720000000, 58263990747749061004495263230853120000000, 79834691873271936727049257340633088000000, -8909250427784645108237531426586624000000, -85838481689476341688978906929954816000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2197055939118991121446403095910154240000, 1379523734126613476083124322435072000000, -22292850845660766827817405895409664000000, -17333006730182105622823422237081600000000, 66501782417460487056174381256409088000000, 77485948612748688229717779199033344000000, -9855961141008708230860864908951552000000, -85803160088055808327779378832343040000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2025581920177374119006313596049162240000, 407042340100243551916120187338752000000, -26521898799511482577996322923610112000000, -4498452993066163393041362419974144000000, 66888272633820890747442177849163776000000, 74859475247261377154261760375521280000000, -7699778693865496854524038093996032000000, -83079507545729278646138343008501760000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[590519069180582663401026997180170240000, -1021235287485634647768423412531200000000, -26953530410121858238314241931083776000000, 7621722468814964450932155035418624000000, 59216106287371967442584618158522368000000, 72464134162533563745615294939267072000000, -2298767057230719755172075515412480000000, -77706831028360470279162911684296704000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1055391425964107204068262446639349760000, -2542036524150772449127878767935488000000, -24511248825069399904406410811670528000000, 13138091040138385640136387493625856000000, 46269415246128711439239866052771840000000, 71725269704676151114575299009839104000000, 7714080624414933351557175598645248000000, -70476762746700635390080639303680000000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1646878394423228637582615065143541760000, -3655339245529234360815314477776896000000, -19896876518944105983789264896262144000000, 7361793341730218340871257402114048000000, 33602711524386692906003299842392064000000, 76991508716688933760548927040389120000000, 25484875824131767443442481422663680000000, -62649656865713499197493659761115136000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[213754489354216288444322465175306240000, -3247654549589516511737505059438592000000, -10234231571906904840150531730046976000000, -11768188575138080257729909361737728000000, 28938980844518991212605885328130048000000, 97605138466677805480941527953833984000000, 56495573949324743905028690575097856000000, -54826610862198678936576052181336064000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane10 : Array (Array ℤ) := #[#[-10016140406371802370407301031667957760000, -103187958018942367712432775078346752000000, -72258360758402676172847612757540864000000, 471224277145643579587877192054341632000000, 388802598055565556549461986932424704000000, 49700389307099300230805620330070016000000, -322515914837044927930587317639577600000000, 51802665553770232188706598311428096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8077792865740215819548142178412789760000, -68600677733905120205135214387658752000000, -26334138111479070077714733000032256000000, 319631127309365845593556912101654528000000, 202514426411953094658812363912773632000000, -25032952855294609618522001217945600000000, -111275693234825631148597304358862848000000, 15220949996644976847171623395000320000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6246674027662457721787012727187701760000, -44996257617932377565842876126986240000000, -3747980221073422247433799162920960000000, 205623791570303987949501039010381824000000, 98852104123966014702426487391256576000000, -17715861748986263813904403437453312000000, -14857851871750844613647677230415872000000, -18298750856487127264336961630896128000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5205352823733700656004253462833397760000, -28106441448644412995610521968312320000000, 7016109578477351206032739663872000000000, 119196787284959897713435689005088768000000, 48788969305969003203103546222313472000000, 15007326168128037695092398967750656000000, 18762879893947371500800798120476672000000, -43280576448784063452187936325369856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3905671750944601210660765531121909760000, -15889728288416525513375382862036992000000, 10231839837000470619091683684384768000000, 55483853404755963801579925071200256000000, 31780164253627003784822015586729984000000, 46004517844110717436937580859883520000000, 22186316260906018270131881993306112000000, -59822083060977352595425037622706176000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2513615396978228751604263054747893760000, -7408834876266764960469536477282304000000, 7458018022641667896572875942920192000000, 12113599334018941027708169361555456000000, 33381452819551341677985399337648128000000, 66050023583501241829350263809376256000000, 14293020896670789305024675686907904000000, -70180709955747083509285853092380672000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1008871938942045060625454906222837760000, -2121080631721772047735463193083904000000, 49092864936252064359604977401856000000, -12662786638543858692207014452396032000000, 43501654680992158757038453602385920000000, 75318220834614845358544716602277888000000, 4765550883050896692447042663874560000000, -76712522032298104785372701767237632000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-110801189424212944730470162901237760000, 500967169985954750196233854255104000000, -9886215776581142086503478258040832000000, -21161209009805101511196068196384768000000, 55191088328868434292024058922926080000000, 77574018618789821282863542039478272000000, -2428053845685086934543933735174144000000, -80888647508399542978136907662229504000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1116980419105372750577370359125770240000, 1101250492036053648907959162372096000000, -19613267301606129605324024039079936000000, -16861156508543742739761814887727104000000, 63868414607426866595650908217933824000000, 76657419406751542617156392954363904000000, -6441328112246548723930025567453184000000, -83114829147149812007337871106113536000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[2025581920177374119006313596049162240000, 407042340100243551916120187338752000000, -26521898799511482577996322923610112000000, -4498452993066163393041362419974144000000, 66888272633820890747442177849163776000000, 74859475247261377154261760375521280000000, -7699778693865496854524038093996032000000, -83079507545729278646138343008501760000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[1624489258806815946616097187550986240000, -886504282969094212446997903835136000000, -29033939304389376255055415048404992000000, 10256292524948818261915165450567680000000, 63352099926901107576535349075116032000000, 72786934953218660279949376761102336000000, -6647413648422741234161659655749632000000, -80355855003402748964497307184660480000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[14436387219098570347308311107338240000, -2231417831195008219549463557963776000000, -27202907658066981452650064507830272000000, 21444097055452010617324771504816128000000, 54064528574508399084703347174801408000000, 70312879150383889337680777231466496000000, -2942196309629772172028553159770112000000, -74983178486033940597521875860455424000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1673316852342191631253242692511989760000, -3258917637630055146933021742989312000000, -22540961764473410567533693652434944000000, 23699436328943938552886301535764480000000, 41537749268561005491167165524475904000000, 68210639993891303299545561726713856000000, 5046783508259484449141741284491264000000, -67753110204374105708439603479838720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2105530387697074383121425484228853760000, -3645708863961675647302493943103488000000, -16608167018736024547172372145242112000000, 13278059344383909639605435586576384000000, 29946235037226839080770141910204416000000, 70068302357719011499730901015724032000000, 20587628555732856975263523038822400000000, -59926004323386969515852623937273856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[227121345043218967142308201617162240000, -2731900536922179700590240746962944000000, -7899151694384108156068955613560832000000, -10858654908840992822194345359704064000000, 24934216503472310037084054359113728000000, 84081083302284835186881829483315200000000, 48926650902825884231752697379815424000000, -52102958319872149254935016357494784000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane11 : Array (Array ℤ) := #[#[-23270451998212449321205252755302645760000, -113628994092767916094276891708489728000000, 22830084797179029302344916486062080000000, 531437298783932128181828587509252096000000, 181669653735267192588064220585656320000000, -63267312008924857897000099676946432000000, -194700765034354517050743996800827392000000, 57175342071139040555682029635633152000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-16148638124446464563883087199217909760000, -70713107463060673549130060198313984000000, 39180562771494825054416246774169600000000, 338784376200849124261015509471854592000000, 55050442611526990240684301862567936000000, -72945161489395358837346380443287552000000, -38440015914561446696592091801190400000000, 20593626514013785214147054719205376000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-11305637656256465380331606708594933760000, -43754242095092869606209260120702976000000, 37367155592100928983945249300676608000000, 201702190100785707593338549897789440000000, 6041646997286399264771100219801600000000, -34011083092144971937617186517942272000000, 24285557464280249397250685713514496000000, -12926074339118318897361530306691072000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8369334297237509594283061259544821760000, -26112428760209321826506698137796608000000, 29604303245979099061892064542195712000000, 105798997668413528314131320137580544000000, -1267853880357846773522493962452992000000, 11451056272051413062431872412286976000000, 38986111921888432471867449478742016000000, -37907899931415255085212505001164800000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5844984497759042082763919861754101760000, -14312603196793753552792331225137152000000, 19979378613811038573390550989275136000000, 41897216778535350247825838985707520000000, 10440346883594114971491756681461760000000, 45782606384518284044866678551478272000000, 33095587113913750293689145759891456000000, -54449406543608544228449606298501120000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3733688959022234533387880575543541760000, -6632909938235677489509539996762112000000, 9318691049451249790910734767489024000000, 3700401268485946067924185012764672000000, 27773150791418203742625405289365504000000, 65432736285856156589769276933537792000000, 21552259227204839662687514397769728000000, -64808033438378275142310421768175616000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1933139179297603692580936397629685760000, -2157427692552633474591702833430528000000, -2028588204495662607140869782896640000000, -13841958705539402928935269017059328000000, 43552088887472488422130233007669248000000, 73554841566308680251713236651474944000000, 11184324892252803943528672769605632000000, -71339845514929296418397270443032576000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1065605175910659070611682378918133760000, -210653833021092247758656319258624000000, -13023646548371245713482163406503936000000, -15561250903157851976241338954809344000000, 54509016557727722080314271960399872000000, 75114053184488364792877245303619584000000, 4047722772340787093951753125625856000000, -75515970991030734611161476338024448000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-58627333674446402626837209164021760000, -91085559169337019852027492040704000000, -21923464287811017505776683949490176000000, -6577609500402432459627528613527552000000, 59653760013313593012027106233679872000000, 74103144619629090129154479583395840000000, -136599711075534335362976238796800000000, -77742152629781003640362439781908480000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[590519069180582663401026997180170240000, -1021235287485634647768423412531200000000, -26953530410121858238314241931083776000000, 7621722468814964450932155035418624000000, 59216106287371967442584618158522368000000, 72464134162533563745615294939267072000000, -2298767057230719755172075515412480000000, -77706831028360470279162911684296704000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[14436387219098570347308311107338240000, -2231417831195008219549463557963776000000, -27202907658066981452650064507830272000000, 21444097055452010617324771504816128000000, 54064528574508399084703347174801408000000, 70312879150383889337680777231466496000000, -2942196309629772172028553159770112000000, -74983178486033940597521875860455424000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1629408082881962988717846420007157760000, -3094646928457922854187640545083392000000, -23276714684436491948301542668369920000000, 29703792047366720656473101961265152000000, 45504038742133180728014628559257600000000, 67063958950583410434364699312128000000000, -1524750164819963428358710452289536000000, -69610501968665132230546444536250368000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3224385432750525094610099930671349760000, -3229978678344196520706994687967232000000, -17241093070781538054601676496568320000000, 28295528655701539029059090610388992000000, 35355558842983213042728679300399104000000, 63053143498797992759941425455431680000000, 3848384893171544426008219616280576000000, -62380433687005297341464172155633664000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3468582002120633943455982264527093760000, -2491639443935447681077587895910400000000, -11395726993690065544808313340821504000000, 14939736560691684952371772985966592000000, 26219203458115965779018798403158016000000, 61254744196364909090397306564378624000000, 16567302892260103105122069595029504000000, -54553327806018161148877192613068800000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-759627862952547109648040824940789760000, -761275781909391561522762416652288000000, -5408983321982180533568273727356928000000, -10089873358031294404144608168640512000000, 21823864699666806543695848906162176000000, 68691143972237490361023109080809472000000, 41642672565111828875269801418686464000000, -46730281802503340887959585033289728000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane12 : Array (Array ℤ) := #[#[-31615400881457136918734048662923509760000, -92900060848349998179224330591797248000000, 82660691547250860791979565664698368000000, 438273588749012114422970070872358912000000, 13120570462975734422145970615615488000000, -90167342407843850058127801602539520000000, -59321117093421934128462482141872128000000, 64405410352798875444764302016249856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-20656850659104107109227707288529141760000, -54240715185207805734806396703080448000000, 77216599911208994023825456591011840000000, 262281199526943293240009287784202240000000, -60828491699754492743935932588097536000000, -68516417602590844249282760354562048000000, 41632085978030321349511213989494784000000, 27823694795673620103229327099822080000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-13899469724682346476649380782549237760000, -32464365321443183425660848936321024000000, 57716030588128874007988369537105920000000, 143040562909777227434256618007560192000000, -64855414206932890032077131053268992000000, -19216432422785772531176372296482816000000, 70337317806724338553907041303265280000000, -5696006057458484008279257926074368000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-9922727187150917647951825414662389760000, -19495190342427472113364115669385216000000, 37257885815348736326093804018860032000000, 64926268935141890866429709896384512000000, -39286425451978405948524021267038208000000, 26314506489231073063685464906530816000000, 65789621390327900140351992895635456000000, -30677831649755420196130232620548096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-6834846666082008897216623645829365760000, -11261822889635615171626701466632192000000, 19829585769953117558748155587067904000000, 17357248812260518918918580314570752000000, -7333963049186304648992311820156928000000, 56872459499500407774193535862964224000000, 50257061841505300566324200997912576000000, -47219338261948709339367333917884416000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4514217289990024647840050850834677760000, -5969245635627254375115885316669440000000, 5539081667392304855283903215173632000000, -7238791910568573516234572257296384000000, 19535170676828174231903835223228416000000, 72333848221249108764069691662532608000000, 34735627866408119821088043992875008000000, -57577965156718440253228149387558912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2792900210789735952413834593708277760000, -2898222742860017759025585696276480000000, -6300442776606005438196070502891520000000, -14837349584129287986746760389197824000000, 37332372360506177468310068599455744000000, 77249755363295879407832171299209216000000, 23199155644209352547007893172387840000000, -64109777233269461529314998062415872000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2191202451290061165831573655529717760000, -1649603865688311253952377965772800000000, -15768249304210847433574121182593024000000, -10694947777011201908321105454563328000000, 46282912252832897029447685045747712000000, 76765626993225586965649403236319232000000, 15791482567206714026504929696284672000000, -68285902709370899722079203957407744000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1492786719761162360478371885623541760000, -1750838254900925900636649601105920000000, -22151170277125930979372541344219136000000, 217748650171758986886460219588608000000, 48467111696227800946157206709993472000000, 74463674020500437403439830040313856000000, 11108038301020944508921462212526080000000, -70512084348121168751280167401291776000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1055391425964107204068262446639349760000, -2542036524150772449127878767935488000000, -24511248825069399904406410811670528000000, 13138091040138385640136387493625856000000, 46269415246128711439239866052771840000000, 71725269704676151114575299009839104000000, 7714080624414933351557175598645248000000, -70476762746700635390080639303680000000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1673316852342191631253242692511989760000, -3258917637630055146933021742989312000000, -22540961764473410567533693652434944000000, 23699436328943938552886301535764480000000, 41537749268561005491167165524475904000000, 68210639993891303299545561726713856000000, 5046783508259484449141741284491264000000, -67753110204374105708439603479838720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3224385432750525094610099930671349760000, -3229978678344196520706994687967232000000, -17241093070781538054601676496568320000000, 28295528655701539029059090610388992000000, 35355558842983213042728679300399104000000, 63053143498797992759941425455431680000000, 3848384893171544426008219616280576000000, -62380433687005297341464172155633664000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4721447244901579983762901834672373760000, -2105224956337824956044235281268736000000, -10956325687722017363688843072503808000000, 24531833517092149231373993222602752000000, 28328914799700287996188264356642816000000, 56365437907102002863114099317800960000000, 6277601625350715065231684721967104000000, -55150365405345462452381899775016960000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4979919289515397596215895763200245760000, -33798016226136879930329712820224000000, -6303619456934826919741279797510144000000, 11674384791734091510316384307380224000000, 21291082721135827206518848169705472000000, 50654829643880618433868278169337856000000, 15846519010139871448997502337941504000000, -47323259524358326259794920232452096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2268142334447953513739991775979765760000, 2292160896615054649587309452722176000000, -3528442951330621759702707260620800000000, -8993295040516942535678038848307200000000, 16326945736254512642285960322613248000000, 51745103582846262329546507104026624000000, 37330162442835707284463691057070080000000, -39500213520843505998877312652673024000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane13 : Array (Array ℤ) := #[#[-26817684230660637409947225239070965760000, -51615022989631442610898798997667840000000, 71710545740787631044694323952091136000000, 227161607818402468202233189197938688000000, -55404340012321954860030347565858816000000, -13201614988324527950328106007396352000000, 85671218961965415500816193826062336000000, 72232516233786011637351281558814720000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-17002021014417585608851579201136885760000, -26849440323526020577769877065957376000000, 64735161910190384771891366631309312000000, 117800322935881607366626131245531136000000, -100734792572703190555222166646816768000000, 3969907270002759819525780437729280000000, 131110793696589791022407113689268224000000, 35650800676660756295816306642386944000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-11324307216926638064229067177863413760000, -15984349928207264369515005021782016000000, 43251090814650085340914815483248640000000, 49745402095743757284906791205863424000000, -81941221652277440318301318370295808000000, 40450028783906686057901666385002496000000, 125589601686649064257151423402213376000000, 2131099823528652184307721616490496000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-8139784893859060376627000540670197760000, -10796320996906274516154625007026176000000, 22177221957783629778629451677958144000000, 9710194386913223236719141778882560000000, -42248539355396093901845598119657472000000, 71591693900794743936982673195532288000000, 101587572107760939275219995421835264000000, -22850725768768284003543253077983232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5645738791664949602083226146056437760000, -7603157318238348059427505937842176000000, 6097317478034197228911502521532416000000, -11057630502327078564348054315466752000000, -4640980271823242705537848980799488000000, 89626941322878038055712682944757760000000, 76206895529603357225138147945349120000000, -39392232380961573146780354375319552000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3851765483351088946216299235387637760000, -5246706844152053669261732934057984000000, -5092056638130708053518002702778368000000, -18528059741114984447674349606928384000000, 21475348672460683888028450134425600000000, 95611839072575119582730235370536960000000, 56501273177630841285462897897504768000000, -49750859275731304060641169844994048000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2638644813875416007085404108630261760000, -3673615419240243971137560524095488000000, -12746144452541245338099482231832576000000, -17091358707990279251397710777942016000000, 34944188656662159486989464202379264000000, 93913825953926384464083608961810432000000, 43590180779698277376256870484803584000000, -56282671352282325336728018519851008000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2475818851467813288385017890482421760000, -3031362230766316888901115130675200000000, -17784226864545265023379751496056832000000, -10300775913006774318505910511599616000000, 38767511528075954154867316922253312000000, 88838756315187198452084629114454016000000, 35705354457117952104623295776686080000000, -60458796828383763529492224414842880000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2047980358318045037866100578855157760000, -3196914538759037807587932342583296000000, -20284529076504382552994767806922752000000, -1244771164904317064653511596179456000000, 37152956315775955547812607953993728000000, 82994944917767912711658746280935424000000, 30316706119675669418566522773700608000000, -62684978467134032558693187858726912000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-1646878394423228637582615065143541760000, -3655339245529234360815314477776896000000, -19896876518944105983789264896262144000000, 7361793341730218340871257402114048000000, 33602711524386692906003299842392064000000, 76991508716688933760548927040389120000000, 25484875824131767443442481422663680000000, -62649656865713499197493659761115136000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2105530387697074383121425484228853760000, -3645708863961675647302493943103488000000, -16608167018736024547172372145242112000000, 13278059344383909639605435586576384000000, 29946235037226839080770141910204416000000, 70068302357719011499730901015724032000000, 20587628555732856975263523038822400000000, -59926004323386969515852623937273856000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3468582002120633943455982264527093760000, -2491639443935447681077587895910400000000, -11395726993690065544808313340821504000000, 14939736560691684952371772985966592000000, 26219203458115965779018798403158016000000, 61254744196364909090397306564378624000000, 16567302892260103105122069595029504000000, -54553327806018161148877192613068800000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-4979919289515397596215895763200245760000, -33798016226136879930329712820224000000, -6303619456934826919741279797510144000000, 11674384791734091510316384307380224000000, 21291082721135827206518848169705472000000, 50654829643880618433868278169337856000000, 15846519010139871448997502337941504000000, -47323259524358326259794920232452096000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-5560055077330571127981370861431029760000, 2918282886756866603330437229051904000000, -3476971614463992844053572682252288000000, 3839974405629885107099313874403328000000, 14143711797637447291629823158386688000000, 40455628645464285010786018457026560000000, 22059353492142560457210720191250432000000, -39496153643371190067207940689887232000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3101106750121173759479905429235957760000, 4197746074044633902255517953163264000000, -2689389839226839664156109380255744000000, -7202714473505609269186287561080832000000, 5703291329785285671034453015658496000000, 35256564095811005835950897768693760000000, 39745188396195441277790798405959680000000, -31673107639856369806290333110108160000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterYPlane14 : Array (Array ℤ) := #[#[-648610482910797255683273404459253760000, -5689669774372645699667955604783104000000, -20663114447398173388330432651591680000000, -20960366377799380071863134715904000000000, 44586410127891059076438656739704832000000, 186136412816992855755919263654739968000000, 247878988575537296253797369798197248000000, 80055562237300831898268889138593792000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[95160094309566768360371125475082240000, 1485099846189085098258230440624128000000, -4732661159334668321110574443266048000000, -35767039543813814384607767889444864000000, -12374259214763659109126893134151680000000, 162105160802044888031184784585654272000000, 237363209347477304179672002651488256000000, 43473846680175576556733914222166016000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[62047592016539263917612903683850240000, 200751695554430853889364638826496000000, -8695311090330480134229242677297152000000, -37408138853673190825222736877453312000000, -5152880102198322370533398289580032000000, 161638689384115108059713784879513600000000, 197173867873045345805431284021854208000000, 9954145827043472445225329196269568000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-352391109970856941468283439950069760000, -2276155635058664272918858835165184000000, -15129811544621000686716211867680768000000, -33513379396810712589352351247106048000000, 20796532232342825099928354567487488000000, 162966284621671981715817711928344576000000, 153275779505809046615789965726973952000000, -15027679765253463742625645498204160000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-241927642178425204552751401150709760000, -3455977077592945516188134881099776000000, -18324579346649693107004545311965184000000, -28065955713033455347870028582092800000000, 42736234469534886435325362158174208000000, 158737231304551164961721740337086464000000, 117605260272459994450320551929970688000000, -31569186377446752885862746795540480000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-131717127253520952796756680911093760000, -3337275242501353746146242219474944000000, -18167895337984249209117485234651136000000, -22884798392899016481585397279752192000000, 52820539039265309692541033156444160000000, 148939637700928195392257981084073984000000, 93273723917755655676872698097565696000000, -41927813272216483799723562265214976000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-105692932822082045500525299640565760000, -2802105926840651006467305143009280000000, -16315877456565019224833686417440768000000, -18631709062858715356314180840849408000000, 51839419381520618352538146746400768000000, 136175967686711800276590121747218432000000, 78546285718232807493207283350896640000000, -48459625348767505075810410940071936000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-650359982914087541222817260120309760000, -2612632534462477150982607778873344000000, -14173300181663721192929888154157056000000, -15432813430096394179735162963623936000000, 44432328462158149903996308493959168000000, 122892577062525984853327040722501632000000, 69742580524218307831109586669010944000000, -52635750824868943268574616835063808000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-426542232576684136371185145096437760000, -2926406967655149384420946366955520000000, -12222328127930437346600119368155136000000, -13203772061991868981458532753735680000000, 35674622372854077691894070815752192000000, 110160550863449064635382938361397248000000, 63207002489663024337245997405044736000000, -54861932463619212297775580278947840000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[213754489354216288444322465175306240000, -3247654549589516511737505059438592000000, -10234231571906904840150531730046976000000, -11768188575138080257729909361737728000000, 28938980844518991212605885328130048000000, 97605138466677805480941527953833984000000, 56495573949324743905028690575097856000000, -54826610862198678936576052181336064000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[227121345043218967142308201617162240000, -2731900536922179700590240746962944000000, -7899151694384108156068955613560832000000, -10858654908840992822194345359704064000000, 24934216503472310037084054359113728000000, 84081083302284835186881829483315200000000, 48926650902825884231752697379815424000000, -52102958319872149254935016357494784000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-759627862952547109648040824940789760000, -761275781909391561522762416652288000000, -5408983321982180533568273727356928000000, -10089873358031294404144608168640512000000, 21823864699666806543695848906162176000000, 68691143972237490361023109080809472000000, 41642672565111828875269801418686464000000, -46730281802503340887959585033289728000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-2268142334447953513739991775979765760000, 2292160896615054649587309452722176000000, -3528442951330621759702707260620800000000, -8993295040516942535678038848307200000000, 16326945736254512642285960322613248000000, 51745103582846262329546507104026624000000, 37330162442835707284463691057070080000000, -39500213520843505998877312652673024000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-3101106750121173759479905429235957760000, 4197746074044633902255517953163264000000, -2689389839226839664156109380255744000000, -7202714473505609269186287561080832000000, 5703291329785285671034453015658496000000, 35256564095811005835950897768693760000000, 39745188396195441277790798405959680000000, -31673107639856369806290333110108160000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000],
    #[-77571334586818314646535219718389760000, -25156746765715469265706237820928000000, -643467942151022658801360917495808000000, -4880259934326073266602225021485056000000, -9474172869670691352319614561288192000000, 22574822503033074287900523258445824000000, 53191489145748879444151255374495744000000, -23850061636341549545372725530329088000000, -29143486306300984807828703812780032000000, 57020248144356790711619582982881280000000, 34833584963368349489754642472501248000000, -16781283016963523283437814527557632000000, -12611436680118196755245473424474112000000, 2571227138222113689925339192492032000000, 2398014891171150104714088693104640000000]]

private def gridAfterY : Bernstein.IntTensor := #[gridAfterYPlane0, gridAfterYPlane1, gridAfterYPlane2, gridAfterYPlane3, gridAfterYPlane4, gridAfterYPlane5, gridAfterYPlane6, gridAfterYPlane7, gridAfterYPlane8, gridAfterYPlane9, gridAfterYPlane10, gridAfterYPlane11, gridAfterYPlane12, gridAfterYPlane13, gridAfterYPlane14]


private theorem weights_eq : weights 14 = exactWeights := by
  decide +kernel

private theorem grid_x_eq : separableX 14 exactWeights reducedPolynomial = gridAfterX := by
  decide +kernel

private theorem grid_y_eq : separableY 14 exactWeights gridAfterX = gridAfterY := by
  decide +kernel

private theorem grid_z_eq :
    separableZ 14 exactWeights gridAfterY =
      scaleGrid 14 487635591319849461834842112000000 FourDimCert.rootPoly := by
  decide +kernel

theorem polynomial_grid_eq :
    separableGrid 14 reducedPolynomial = scaleGrid 14 487635591319849461834842112000000 FourDimCert.rootPoly := by
  rw [separableGrid, weights_eq, grid_x_eq, grid_y_eq, grid_z_eq]

theorem eval_separable (d : ℕ) (p : List Term)
    (hp : ∀ a ∈ p, a.yDegree ≤ d ∧ a.zDegree ≤ d) (u v t : ℝ) :
    Bernstein.intEval ⟨d,d,d⟩ (separableGrid d p) u v t =
      Bernstein.intEval ⟨d,d,d⟩ (grid d p) u v t := by
  simp only [Bernstein.intEval, Bernstein.tensorEval_eq_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [separableGrid_eval d p hp i j k (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem rootPoly_correct (x y z : ℝ) :
    161061273600 * Bernstein.intEval FourDimCert.rootPolyDegree FourDimCert.rootPoly x y z =
    962455385274521852313600 *
      evaluate reducedPolynomial (-1 + (3/2)*x) (-1 + (3/2)*y) (-1 + (3/2)*z) := by
  have h := grid_sound 14 (Or.inr rfl) _ polynomial_grid_degrees x y z
  rw [← eval_separable 14 reducedPolynomial (fun a ha => (polynomial_grid_degrees a ha).2),
    polynomial_grid_eq, eval_scale] at h
  unfold FourDimCert.rootPolyDegree
  norm_num [weightScale, Nat.factorial] at h ⊢
  linarith

end Kissing4Arithmetic

theorem solution (u v t : ℝ) :
    161061273600 * FourDimCert.rootBox.eval FourDimCert.rootPolyDegree FourDimCert.rootPoly u v t =
      962455385274521852313600 * Kissing4Arithmetic.evaluate Kissing4Arithmetic.reducedPolynomial u v t := by
  unfold Bernstein.Box.eval
  rw [Kissing4Arithmetic.rootPoly_correct]
  have norm (x : ℝ) : -1 + (3/2) * Bernstein.Interval.normalized ⟨-1,1/2⟩ x = x := by
    norm_num [Bernstein.Interval.normalized]
    ring
  change 962455385274521852313600 * Kissing4Arithmetic.evaluate Kissing4Arithmetic.reducedPolynomial
      (-1+(3/2)*Bernstein.Interval.normalized ⟨-1,1/2⟩ u)
      (-1+(3/2)*Bernstein.Interval.normalized ⟨-1,1/2⟩ v)
      (-1+(3/2)*Bernstein.Interval.normalized ⟨-1,1/2⟩ t) = _
  rw [norm, norm, norm]

#print axioms solution
