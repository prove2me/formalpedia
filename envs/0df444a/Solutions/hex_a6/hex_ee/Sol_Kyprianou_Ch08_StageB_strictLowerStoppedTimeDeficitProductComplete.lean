-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictLowerStoppedTimeDeficitProductComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:29.906761+00:00
-- url     : https://prove2.me/submissions/a9bc151b-8381-49d0-98b4-5bc4a6d053ae

import Theorems.hex_85.hex_e7.Thm_Kyprianou_Ch08_StageB_stoppedTimeDeficitAndFuturePathProduct
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_87.hex_b1.Thm_Kyprianou_Ch04_exercise49ProgressiveV6
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- At the first strict lower passage of an all-path right-continuous
    Lévy process on a complete space, the actual time/value pair has
    product law with the full future increment path on finite passage. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (a : ℝ) :
    let τ := tauMinus X a
    let μ := P.restrict {w | τ w ≠ ⊤}
    let r := fun w => (τ w).untopD 0
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w-X (r w) w
    Measurable τ ∧
      μ.map (fun w => ((r w,-X (r w) w),Y w)) =
        (μ.map (fun w => (r w,-X (r w) w))).prod (P.map (fun w t => X t w)) := by
  classical
  intro τ μ r Y
  have hM (t : ℝ≥0) : Measurable (X t) := hJ.comp (measurable_const.prodMk measurable_id)
  obtain ⟨F,hF⟩ := completedNaturalFiltrationExistsV1 P X hM
  haveI : F.IsRightContinuous := completedNaturalLevyFiltrationRightContinuous P X hX F hF
  have hFA : Adapted F X := by
    intro t
    apply measurable_iff_comap_le.mpr
    rw [hF t]
    apply le_trans _ le_sup_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  let C : ℝ≥0 → Ω → ℝ := fun t w => X t w - a
  obtain ⟨hTm,hTs,_⟩ := strictRuinClockMeasurableAndPredictableSurvival F C
    (fun t => (hFA t).sub measurable_const) (fun w t => (hR w t).sub continuousWithinAt_const)
  have heq : (fun w => sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧
      (u : WithTop ℝ≥0) = t ∧ C u w < 0}) = τ := by
    funext w
    simp only [τ,tauMinus,C,sub_neg]
  rw [heq] at hTm hTs
  have hT : MeasureTheory.IsStoppingTime F τ := by
    rw [← Filtration.IsRightContinuous.eq (𝓕 := F)]
    exact hTs
  have hProg := Kyprianou.Ch04.exercise49ProgressiveV6 F X hM hR hFA
  exact ⟨hTm,stoppedTimeDeficitAndFuturePathProduct P F X hX hF hJ τ hT hProg⟩
