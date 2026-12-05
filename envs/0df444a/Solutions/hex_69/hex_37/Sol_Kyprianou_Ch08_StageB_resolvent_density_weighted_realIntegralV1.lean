-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.resolvent_density_weighted_realIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:36.183916+00:00
-- url     : https://prove2.me/submissions/82fc0c03-88a9-4dea-89e1-f36f8712a318

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (U : Measure ℝ) (u : ℝ → ℝ) (g : ℝ → ℝ≥0∞)
    (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    (hg : Measurable g) (hgfin : ∀ x, g x ≠ ⊤)
    (hgs : ∀ x < 0, g x = 0)
    (hU : U = volume.withDensity (fun x => ENNReal.ofReal (u x))) :
    (∫⁻ x, g x ∂U).toReal = ∫ x in Ici (0 : ℝ), u x * (g x).toReal ∂volume := by
  rw [hU, lintegral_withDensity_eq_lintegral_mul _ hu.ennreal_ofReal hg,
    ← integral_indicator measurableSet_Ici]
  have heq : (Ici (0 : ℝ)).indicator (fun x => u x * (g x).toReal) = fun x => u x * (g x).toReal := by
    funext x
    by_cases hx : x ∈ Ici (0 : ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hgs x (lt_of_not_ge hx), ENNReal.toReal_zero, mul_zero]
  rw [heq, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => mul_nonneg (hun x) ENNReal.toReal_nonneg)
    (hu.mul hg.ennreal_toReal).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro x
  change ENNReal.ofReal (u x) * g x = ENNReal.ofReal (u x * (g x).toReal)
  rw [ENNReal.ofReal_mul (hun x), ENNReal.ofReal_toReal (hgfin x)]
