-- Prove2me | solution 1 for productOfNormalisedDiscountedPotentialsV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:21:06.649361+00:00
-- url     : https://prove2.me/submissions/3fed3e91-271b-4950-820f-babba34a46ea

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (U V : Measure (ℝ × ℝ)) [SFinite V] (p : ℝ) (a b : ENNReal) :
    (a • U.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))).prod
      (b • V.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))) =
    (a*b) • (U.prod V).withDensity (fun z =>
      ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1)))) := by
  have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p * z.1))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_fst))
  rw [Measure.prod_smul_left]
  rw [Measure.prod_smul_right]
  rw [prod_withDensity hf hf]
  rw [smul_smul]
  congr 1
  refine withDensity_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  show ENNReal.ofReal (Real.exp (-p * z.1.1)) * ENNReal.ofReal (Real.exp (-p * z.2.1))
      = ENNReal.ofReal (Real.exp (-p * (z.1.1 + z.2.1)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hexp : -p * z.1.1 + -p * z.2.1 = -p * (z.1.1 + z.2.1) := by ring
  rw [hexp]
