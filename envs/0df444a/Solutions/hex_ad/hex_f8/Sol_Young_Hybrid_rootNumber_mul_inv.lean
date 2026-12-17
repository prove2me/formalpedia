-- Prove2me | solution 1 for Young.Hybrid.rootNumber_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:39.538252+00:00
-- url     : https://prove2.me/submissions/5aa218d0-9869-4b8a-aed5-5ae26ac66eb5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# The asymmetric functional equation (4.41) (Theorem 1.5, stage B)

For a primitive even Dirichlet character `χ` mod `N` and `Re s > 0`:
`L(1 - s - ir, χ) L(1 - s + ir, χ̄) = N^{2s-1} γ_s(r) L(s + ir, χ̄) L(s - ir, χ)` (`lfun_fe`),
with `γ_s` Young's gamma factor (4.4) (`gammaFac`).

The proof applies Mathlib's functional equation `completedLFunction_one_sub` to `χ` at `s + ir` and
to `χ̄` at `s - ir`. The root numbers multiply to `1` (`rootNumber_mul_inv`): applying the
functional equation twice returns `Λ(2, χ)`, which is not zero.
-/

open Complex DirichletCharacter

namespace Young.Hybrid

variable {N : ℕ} [NeZero N]

theorem isPrimitive_inv {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold IsPrimitive at *; rwa [conductor_inv]



theorem completedLFunction_two_ne_zero (χ : DirichletCharacter ℂ N) :
    completedLFunction χ 2 ≠ 0 := by
  have hL := LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
  rw [LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl two_ne_zero)] at hL
  exact (div_ne_zero_iff.mp hL).1









end Young.Hybrid



open Complex DirichletCharacter
open Young
open Young.Hybrid
variable {N : ℕ} [NeZero N]

/-- The root numbers of `χ` and `χ̄` multiply to `1`. -/
theorem solution {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have h1 := hχ.completedLFunction_one_sub (-1)
  have h2 := (isPrimitive_inv hχ).completedLFunction_one_sub 2
  rw [inv_inv] at h2
  have e1 : (1 : ℂ) - -1 = 2 := by norm_num
  have e2 : (1 : ℂ) - 2 = -1 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  rw [h2] at h1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : (N : ℂ) ^ ((-1 : ℂ) - 1 / 2) * (N : ℂ) ^ ((2 : ℂ) - 1 / 2) = 1 := by
    rw [← cpow_add _ _ hN]; norm_num
  have h0 := completedLFunction_two_ne_zero χ
  have : completedLFunction χ 2 * (rootNumber χ * rootNumber χ⁻¹) = completedLFunction χ 2 * 1 := by
    calc _ = ((N : ℂ) ^ ((-1 : ℂ) - 1 / 2) * (N : ℂ) ^ ((2 : ℂ) - 1 / 2)) *
          (rootNumber χ * rootNumber χ⁻¹) * completedLFunction χ 2 := by rw [hp]; ring
      _ = completedLFunction χ 2 * 1 := by rw [mul_one]; nth_rw 2 [h1]; ring
  exact mul_left_cancel₀ h0 this
