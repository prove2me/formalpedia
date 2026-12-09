-- Prove2me | solution 1 for Noba2021.Bridges.levyZeroGaussianWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:14:21.379195+00:00
-- url     : https://prove2.me/submissions/66a8fdeb-3b6d-4857-a89b-aa32d0cac549

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
-- PROVE2ME TARGET PREAMBLE END
import Theorems.hex_62.hex_f3.Thm_Noba2021_Bridges_pureJumpLevyTripletExistenceMinimal
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false
theorem solution
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (hzero : T.gaussianVariance = 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : MeasureTheory.Measure Ω) (X : NNReal → Ω → ℝ),
        MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧
        ∀ (t : NNReal) (ξ : ℝ),
          MeasureTheory.charFun (μ.map (X t)) ξ =
            Complex.exp ((((t : ℝ) : ℂ)) *
              Kyprianou.Ch01.levyTripleExponent T ξ) := by
  obtain ⟨Ω,m,P,X,hP,hX,hM,hC⟩ :=
    Noba2021.Bridges.pureJumpLevyTripletExistenceMinimal T hzero
  refine ⟨Ω,m,P,X,hP,hX,hM,fun t ξ => ?_⟩
  simpa only [Kyprianou.Ch01.levyTripleExponent,hzero,NNReal.coe_zero,zero_mul,zero_div,
    Complex.ofReal_zero,sub_zero] using hC t ξ
