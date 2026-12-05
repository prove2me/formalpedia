-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellin_positive_dilation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:32:42.620334+00:00
-- url     : https://prove2.me/submissions/32020714-e5f7-4151-8b74-a817d1595f1b

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
set_option autoImplicit false

theorem solution (G : ℝ → ℝ) (c ν : ℝ) (hc : 0 < c)
    (hI : IntegrableOn (fun u : ℝ => G u * u^(ν-1)) (Ioi 0)) :
    IntegrableOn (fun u : ℝ => G (c*u) * u^(ν-1)) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), G (c*u) * u^(ν-1)) =
      c^(-ν) * (∫ u in Ioi (0 : ℝ), G u * u^(ν-1)) := by
  let r := ν-1
  let S : Set ℝ := Ioi 0
  let f := S.indicator (fun u : ℝ => G u * u^r)
  let g := S.indicator (fun u : ℝ => G (c*u) * u^r)
  have hm : MeasurableSet S := measurableSet_Ioi
  have hf : Integrable f := (integrable_indicator_iff hm).mpr hI
  have hcomp : Integrable (fun u => f (c*u)) := hf.comp_mul_left' hc.ne'
  have hEq (u : ℝ) : g u = c^(-r)*f (c*u) := by
    by_cases hu : 0 < u
    · have hcu : 0 < c*u := mul_pos hc hu
      dsimp only [g,f]
      rw [indicator_of_mem (show u ∈ S from hu),
        indicator_of_mem (show c*u ∈ S from hcu), Real.mul_rpow hc.le hu.le]
      calc
        _ = G (c*u) * ((c^(-r)*c^r)*u^r) := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
        _ = _ := by ring
    · have hcu := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hu)
      dsimp only [g,f]
      rw [indicator_of_notMem (show u ∉ S from hu),
        indicator_of_notMem (show c*u ∉ S from not_lt.mpr hcu), mul_zero]
  have hg : Integrable g := (hcomp.const_mul (c^(-r))).congr
    (ae_of_all _ fun u => (hEq u).symm)
  refine ⟨(integrable_indicator_iff hm).mp hg,?_⟩
  have hcS : c^(-r)*|c⁻¹| = c^(-ν) := by
    rw [abs_of_pos (inv_pos.mpr hc), ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1
    dsimp [r]
    ring
  calc
    _ = ∫ u, g u := (integral_indicator hm).symm
    _ = c^(-r)*(∫ u, f (c*u)) := by simp_rw [hEq]; rw [integral_const_mul]
    _ = c^(-ν)*(∫ u, f u) := by
      rw [Measure.integral_comp_mul_left, smul_eq_mul, ← mul_assoc, hcS]
    _ = _ := by dsimp only [f]; rw [integral_indicator hm]
