-- Prove2me | solution 1 for measureWithStablePowerLaplaceHasRenewalDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:44:51.704309+00:00
-- url     : https://prove2.me/submissions/9f145546-387d-4e95-a007-91acc17faf71

import Mathlib
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (U : Measure ℝ) (C p : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hU : ∀ s : ℝ, 0 < s →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-s*y)) ∂U) =
        (ENNReal.ofReal (C*s^p))⁻¹) :
    ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ y : ℝ in (B ∩ Ioi 0),
        ENNReal.ofReal (C⁻¹ * y^(p-1) / Real.Gamma p) ∂volume := by
  classical
  let w (y : ℝ) := C⁻¹ * y^(p-1) / Real.Gamma p
  let D : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (w y))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hGamma : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hL (s : ℝ) (hs : 0 < s) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (-s*y)) ∂D) =
      (ENNReal.ofReal (C*s^p))⁻¹ := by
    have hE : Measurable (fun y : ℝ => Real.exp (-s*y)) := by fun_prop
    let f (y : ℝ) := y^(p-1)*Real.exp (-s*y)
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hFpos : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ f y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_nonneg _)
    have hEval : (∫ y in Ioi (0:ℝ), f y) = (1/s)^p * Real.Gamma p := by
      simpa only [f,neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p) hp hs
    have hInt : IntegrableOn f (Ioi 0) volume := by
      by_contra hn
      change ¬ Integrable f (volume.restrict (Ioi (0:ℝ))) at hn
      rw [integral_undef hn] at hEval
      exact (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hGamma)) hEval.symm
    have hCG : 0 ≤ C⁻¹ / Real.Gamma p := by positivity
    have hCGf (y : ℝ) :
        ENNReal.ofReal (w y) * ENNReal.ofReal (Real.exp (-s*y)) =
          ENNReal.ofReal (C⁻¹ / Real.Gamma p) * ENNReal.ofReal (f y) := by
      rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _),← ENNReal.ofReal_mul hCG]
      congr 1
      dsimp only [w,f]
      ring
    rw [show D = (volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (w y)) from rfl,
        lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal hE.ennreal_ofReal]
    simp_rw [Pi.mul_apply,hCGf]
    rw [lintegral_const_mul _ hf.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hInt hFpos,hEval,← ENNReal.ofReal_mul hCG]
    have hsp : 0 < s^p := Real.rpow_pos_of_pos hs _
    have hx : (C⁻¹ / Real.Gamma p) * ((1/s)^p * Real.Gamma p) = (C*s^p)⁻¹ := by
      rw [one_div,Real.inv_rpow hs.le]
      field_simp [hC.ne', hGamma.ne', hsp.ne']
    rw [hx,ENNReal.ofReal_inv_of_pos (mul_pos hC hsp)]
  have hEq : U = D := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro s hs
      rw [hU s hs]
      exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt
        (ENNReal.ofReal_pos.mpr (mul_pos hC (Real.rpow_pos_of_pos hs _)))))
    · intro s hs
      rw [hU s hs,hL s hs]
  intro B hB
  rw [hEq,show D = (volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (w y)) from rfl,
    withDensity_apply _ hB,Measure.restrict_restrict hB]
