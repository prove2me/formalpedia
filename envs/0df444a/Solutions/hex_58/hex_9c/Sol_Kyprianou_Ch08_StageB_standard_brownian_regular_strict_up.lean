-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.standard_brownian_regular_strict_up
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:31.927008+00:00
-- url     : https://prove2.me/submissions/0cbb9f0b-0e13-4d22-bf53-ee8c103f1886

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The exact Chapter 8 Brownian hypothesis implies regularity for the strictly positive half-line. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsStandardBrownian P B) (hM : ∀ t, Measurable (B t)) :
    P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1 := by
  have hL := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P B hB.1 hM
  have hT : IsLevyKhintchineTriplet P B 0 1 0 := by
    refine ⟨by simp, by simp, fun _ => by simp, ?_⟩
    intro t θ
    have he : (∫ w, Complex.exp (Complex.I * (↑(θ * B t w) : ℂ)) ∂P) =
        charFun (P.map (B t)) θ := by
      rw [charFun_apply_real, integral_map (hM t).aemeasurable (by fun_prop)]
      apply integral_congr_ae
      exact ae_of_all P fun w => congrArg Complex.exp (by push_cast; ring)
    rw [he, hB.2.2 t θ]
    congr 1
    simp
    push_cast
    ring
  have hreg := Kyprianou.Ch06.WorkerA.positiveRegularityGaussian
    P B hL 0 1 0 hT zero_lt_one
  exact hreg
