-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramStrictLowerPassageStoppingTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:53.56754+00:00
-- url     : https://prove2.me/submissions/d3faa85b-af9f-4a5f-bcf3-2cf13e0d3203

import Theorems.hex_a1.hex_d3.Thm_AvramDividend_Classical_avram_ws01h_lowerPassage_stopping_rightCont_filtration
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) (y : ℝ) (hy : 0 ≤ y) :
    MeasureTheory.IsStoppingTime F.rightCont (tauMinus (shifted A.X y) 0) := by
  have hEq : tauMinus (shifted A.X y) 0 =
      AvramDividend.Classical.twoSidedExitDownTime A (-y) := by
    funext w
    change sInf {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧
        (u : WithTop ℝ≥0) = v ∧ y + A.X u w < 0} =
       (⨅ u : ℝ≥0, ⨅ _ : A.X u w < -y, (u : WithTop ℝ≥0))
    apply le_antisymm
    · apply le_iInf
      intro u
      apply le_iInf
      intro hu
      have hup : 0 < u := by
        by_contra! h
        have hz : u = 0 := le_antisymm h (show (0 : ℝ≥0) ≤ u from zero_le)
        rw [hz, A.X_zero w] at hu
        linarith
      apply sInf_le
      exact ⟨u, hup, rfl, by linarith⟩
    · apply le_sInf
      rintro _ ⟨u,_,rfl,hu⟩
      exact (iInf_le _ u).trans (iInf_le _ (show A.X u w < -y by linarith))
  rw [hEq]
  exact AvramDividend.Classical.avram_ws01h_lowerPassage_stopping_rightCont_filtration A (-y)
