-- Prove2me | solution 1 for family374_brenier_sharp_scalar_absorption
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T14:16:42.957801+00:00
-- url     : https://prove2.me/submissions/ad9c1740-1622-42ce-879a-bb58952b224e

import Mathlib

set_option autoImplicit false

namespace Family374

/-- The scalar premise in the Brenier midpoint argument is equivalent to the sharp bound. -/
theorem absorption_iff (A B R : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) ↔
      A ≤ (5 / 2 + Real.sqrt 6) * R ^ 2 * B := by
  let x := Real.sqrt A
  let y := R * Real.sqrt B
  let k := Real.sqrt 6 / 2
  have hx : 0 ≤ x := Real.sqrt_nonneg A
  have hy : 0 ≤ y := mul_nonneg hR (Real.sqrt_nonneg B)
  have hx2 : x ^ 2 = A := Real.sq_sqrt hA
  have hy2 : y ^ 2 = R ^ 2 * B := by
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt hB]
  have hr2 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk2 : k ^ 2 = 3 / 2 := by dsimp [k]; nlinarith
  have hk : 1 ≤ k := by
    by_contra! h
    have hsq := (sq_le_sq₀ hk0 (by norm_num : (0 : ℝ) ≤ 1)).2 h.le
    norm_num [hk2] at hsq
  have hky : 0 ≤ k * y := mul_nonneg hk0 hy
  have hyky : y ≤ k * y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hy
  have hscaled : (1 + k) ^ 2 = 5 / 2 + Real.sqrt 6 := by
    calc
      (1 + k) ^ 2 = 1 + 2 * k + k ^ 2 := by ring
      _ = 5 / 2 + Real.sqrt 6 := by rw [hk2]; dsimp [k]; ring
  have hpremise : A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) ↔
      (x - y) ^ 2 ≤ (k * y) ^ 2 := by
    have hcross : R / 2 * (Real.sqrt A * Real.sqrt B) = x * y / 2 := by
      dsimp [x, y]
      ring
    rw [Real.sqrt_mul hA, hcross, ← hy2, ← hx2, mul_pow k, hk2]
    constructor <;> intro h <;> nlinarith
  have hbound : A ≤ (5 / 2 + Real.sqrt 6) * R ^ 2 * B ↔
      x ≤ (1 + k) * y := by
    rw [mul_assoc, ← hy2, ← hscaled, ← hx2, ← mul_pow]
    exact sq_le_sq₀ hx (mul_nonneg (by positivity) hy)
  rw [hpremise, hbound, ← sq_abs (x - y), sq_le_sq₀ (abs_nonneg _) hky, abs_le]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

/-- Equality at positive scales witnesses that the scalar constant cannot be lowered. -/
theorem absorption_least :
    IsLeast {C : ℝ | ∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
        A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) →
        A ≤ C * R ^ 2 * B} (5 / 2 + Real.sqrt 6) := by
  constructor
  · intro A B R hA hB hR h
    exact (absorption_iff A B R hA hB hR).1 h
  · intro C hC
    let c : ℝ := 5 / 2 + Real.sqrt 6
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have premise := (absorption_iff c 1 1 hc (by norm_num) (by norm_num)).2
      (by dsimp [c]; norm_num : c ≤ (5 / 2 + Real.sqrt 6) * (1 : ℝ) ^ 2 * 1)
    have bound := hC c 1 1 hc (by norm_num) (by norm_num) premise
    simpa only [one_pow, mul_one] using bound

/-- Substituting the new scalar factor into the manuscript's coefficient chain. -/
theorem coefficient_chain :
    (2 + 2 * 8 * (5 / 2 + Real.sqrt 6) * 2 : ℝ) = 82 + 32 * Real.sqrt 6 ∧
      82 + 32 * Real.sqrt 6 < 162 := by
  have h : Real.sqrt 6 < 5 / 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  constructor
  · ring
  · linarith

end Family374

theorem solution :
    (∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      (A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) ↔
        A ≤ (5 / 2 + Real.sqrt 6) * R ^ 2 * B)) ∧
    IsLeast {C : ℝ | ∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) →
        A ≤ C * R ^ 2 * B} (5 / 2 + Real.sqrt 6) ∧
    (2 + 2 * 8 * (5 / 2 + Real.sqrt 6) * 2 : ℝ) = 82 + 32 * Real.sqrt 6 ∧
    82 + 32 * Real.sqrt 6 < 162 :=
  ⟨Family374.absorption_iff, Family374.absorption_least, Family374.coefficient_chain⟩
