-- Prove2me | solution 1 for FiniteEnergyPlane.ds_add_I_mul_dt_comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:21:09.016674+00:00
-- url     : https://prove2.me/submissions/981ef5dc-1be2-4d37-b526-2a73befb93e3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.FDeriv.Mul



namespace FiniteEnergyPlane

/-- For `g : ℂ → ℂ` real-differentiable at `c z`, the Cauchy–Riemann operator `∂ₛ + i ∂ₜ` of `ζ ↦ g (c ζ)`
at `z` equals `c̄` times `(∂ₛ g + i ∂ₜ g)(c z)`. -/
theorem ds_add_I_mul_dt_comp_mul_aux (g : ℂ → ℂ) (c z : ℂ) (hg : DifferentiableAt ℝ g (c * z)) :
    ds (fun ζ => g (c * ζ)) z + Complex.I * dt (fun ζ => g (c * ζ)) z =
      (starRingEnd ℂ) c * (ds g (c * z) + Complex.I * dt g (c * z)) := by
  have hm : HasFDerivAt (fun ζ : ℂ => c * ζ) (c • ContinuousLinearMap.id ℝ ℂ) z :=
    HasFDerivAt.const_mul (hasFDerivAt_id (𝕜 := ℝ) z) c
  have hcomp := hg.hasFDerivAt.comp z hm
  have hfd : fderiv ℝ (fun ζ => g (c * ζ)) z = (fderiv ℝ g (c * z)).comp (c • ContinuousLinearMap.id ℝ ℂ) :=
    hcomp.fderiv
  simp only [ds, dt]
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  set L := fderiv ℝ g (c * z)
  have h1 : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : c * Complex.I = (-c.im : ℝ) • (1 : ℂ) + (c.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have e1 : L c = (c.re : ℝ) • L 1 + (c.im : ℝ) • L Complex.I := by
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul]
  have e2 : L (c * Complex.I) = (-c.im : ℝ) • L 1 + (c.re : ℝ) • L Complex.I := by
    rw [h2, map_add, map_smul, map_smul]
  rw [e1, e2, hconj]
  simp only [Complex.real_smul]
  push_cast
  linear_combination ((c.im : ℂ) * L Complex.I) * Complex.I_sq

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (g : ℂ → ℂ) (c z : ℂ) (hg : DifferentiableAt ℝ g (c * z)) :
    ds (fun ζ => g (c * ζ)) z + Complex.I * dt (fun ζ => g (c * ζ)) z =
      (starRingEnd ℂ) c * (ds g (c * z) + Complex.I * dt g (c * z)) :=
  ds_add_I_mul_dt_comp_mul_aux g c z hg
