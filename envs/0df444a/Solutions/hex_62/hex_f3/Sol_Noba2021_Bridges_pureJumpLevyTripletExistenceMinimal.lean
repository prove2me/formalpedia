-- Prove2me | solution 1 for Noba2021.Bridges.pureJumpLevyTripletExistenceMinimal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:14:14.369815+00:00
-- url     : https://prove2.me/submissions/339847fb-98cc-491d-a984-4b63e75ffada

import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
-- PROVE2ME TARGET PREAMBLE END
import Theorems.hex_c9.hex_6c.Thm_ProbabilityTheory_exists_isLevyProcess_pureJump
import Theorems.hex_67.hex_49.Thm_ProbabilityTheory_LevyKhintchineTriple_exponent_def
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem solution (T : ProbabilityTheory.LevyKhintchineTriple)
    (hzero : T.gaussianVariance=0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : MeasureTheory.Measure Ω) (X : NNReal → Ω → ℝ),
        MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧ ∀ (t : NNReal) (ξ : ℝ),
          MeasureTheory.charFun (μ.map (X t)) ξ = Complex.exp ((((t:ℝ):ℂ))*
            (Complex.I*((T.drift*ξ:ℝ):ℂ) +
              MeasureTheory.integral T.levyMeasure (ProbabilityTheory.levyCompensatedIntegrand ξ))) := by
  obtain ⟨Ω,m,P,X,hP,hX,hM,hC⟩ :=
    ProbabilityTheory.exists_isLevyProcess_pureJump T.drift T.levyMeasure_isLevyMeasure
  have he : (ProbabilityTheory.LevyKhintchineTriple.mk T.drift 0 T.levyMeasure T.levyMeasure_isLevyMeasure)=T := by
    cases T
    congr
    exact hzero.symm
  refine ⟨Ω,m,P,X,hP,hX,hM,fun t ξ => ?_⟩
  have H := hC t ξ
  rw [he,ProbabilityTheory.LevyKhintchineTriple.exponent_def] at H
  rw [hzero] at H
  convert H using 2 <;> push_cast <;> ring
