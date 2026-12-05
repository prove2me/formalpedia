-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_actual_H_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:21.414751+00:00
-- url     : https://prove2.me/submissions/ac2a9414-2abb-4dd0-8786-ab46cca23a2d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_a9.hex_83.Thm_Kyprianou_Ch08_StageB_source_gou_actual_conditional_mgf
import Theorems.hex_0c.hex_34.Thm_Kyprianou_Ch08_StageB_source_gou_H_martingale_from_conditional_mgf

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y ν : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hIy : HIsIntegrable ψ M.meanReversion ν y) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (-(M.meanReversion*ν)*(t:ℝ))*Htransform ψ M.meanReversion ν (GOUPath M y t w))
      M.filtration P := by
  have h := Kyprianou.Ch08.StageB.source_gou_actual_conditional_mgf P M ψ y hψ hLog
  have hRep := Kyprianou.Ch08.StageB.actualGOUIntegralPathwiseRepresentationV1 Ω P M
  have h0 : ∀ᵐ w ∂P, GOUPath M y 0 w = y := by
    filter_upwards [hRep] with w hw
    have hv := hw 0
    have hx := congrFun M.driver.levy.start_zero w
    have hi : M.stochasticIntegral 0 w = 0 := by
      simpa [hx] using hv
    simp [GOUPath,hi]
  exact Kyprianou.Ch08.StageB.source_gou_H_martingale_from_conditional_mgf M ψ y ν hψ hLog
    hIy h0 h.1 h.2
