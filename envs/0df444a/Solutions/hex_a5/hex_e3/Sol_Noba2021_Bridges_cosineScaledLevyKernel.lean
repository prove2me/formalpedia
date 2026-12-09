-- Prove2me | solution 1 for Noba2021.Bridges.cosineScaledLevyKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:27.985922+00:00
-- url     : https://prove2.me/submissions/e4c4a052-e03a-4bc3-a1e3-beb2d089c49f

import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [SFinite μ] (r : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z,
      ENNReal.ofReal (r * ((1-Real.cos (t*(z/r)))/t^2)) ∂μ) ≤
      ENNReal.ofReal (5/2) * (∫⁻ z, ENNReal.ofReal |z| ∂μ) := by
  let f (t z : ℝ) := ENNReal.ofReal (r * ((1-Real.cos (t*(z/r)))/t^2))
  have hf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  change (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) ≤ _
  rw [lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  have he (t : ℝ) : f t z = ENNReal.ofReal r *
      ENNReal.ofReal ((1-Real.cos (t*(z/r)))/t^2) := ENNReal.ofReal_mul hr.le
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal ((5/2)*|z/r|) := by
      gcongr
      exact Noba2021.Bridges.cosineMomentUpper (z/r)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hr.le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/2)]
      congr 1
      rw [abs_div,abs_of_pos hr]
      field_simp
