-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.competingAvramReservePredictableDataV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:20.201851+00:00
-- url     : https://prove2.me/submissions/6353259c-7e1a-4bb1-b5ee-f0edd03c9562

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (n : ℕ) (B : Fin n → SpectrallyNegativeLevy P F)
    (x : ℝ) :
    let Y := fun t w => x + ∑ i, (B i).X t w
    let L := fun p : ℝ≥0 × Ω => Function.leftLim (fun t => Y t p.2) p.1
    let τ := tauMinus Y 0
    Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) ∧
    Measurable[F.rightCont.predictable] L ∧ Measurable τ ∧
    MeasurableSet[F.rightCont.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} ∧
    (∀ w : Ω, {t : ℝ≥0 | ¬ ContinuousAt (fun s => Y s w) t}.Countable) ∧
    (∀ (w : Ω) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (L (t,w)))) := by
  intro Y L τ
  have hAd : Adapted F Y := by
    intro t
    exact measurable_const.add (Finset.measurable_sum _ fun j _ => (B j).adapted t)
  have hYright (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t := by
    have hC : Tendsto (fun _ : ℝ≥0 => x) (𝓝[Ici t] t) (𝓝 x) := tendsto_const_nhds
    exact hC.add (tendsto_finsetSum Finset.univ (fun j _ => (B j).rightCont w t))
  have hYleft (w : Ω) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (L (t,w))) := by
    have hC : Tendsto (fun _ : ℝ≥0 => x) (𝓝[<] t) (𝓝 x) := tendsto_const_nhds
    have hf := hC.add (tendsto_finsetSum Finset.univ (fun j _ =>
      tendsto_leftLim_of_tendsto ((B j).leftLim w t ht)))
    exact tendsto_leftLim_of_tendsto ⟨_,hf⟩
  have hA : StronglyAdapted F.rightCont Y := by
    intro t
    exact (hAd t).stronglyMeasurable.mono (F.le_rightCont t)
  have h0 : StronglyMeasurable[F.rightCont 0] (fun w => L (0,w)) := by
    have he : (fun w => L (0,w)) = Y 0 := by
      funext w
      exact leftLim_eq_of_isBot (f := fun s => Y s w) (show IsBot (0 : ℝ≥0) from isBot_bot)
    rw [he]
    exact hA 0
  have hPred : Measurable[F.rightCont.predictable] L :=
    (adaptedGenuineLeftLimitStronglyPredictableV1 F.rightCont Y (fun t w => L (t,w)) hA h0 hYleft).measurable
  obtain ⟨hτ,_,hτpre⟩ := strictRuinClockMeasurableAndPredictableSurvival F Y hAd hYright
  have hY : Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y
      (fun t => (hAd t).mono (F.le t) le_rfl) hYright
  exact ⟨hY,hPred,hτ,hτpre,fun w =>
    Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1 (fun t => Y t w) (hYright w)
      (fun t ht => ⟨_,hYleft w t ht⟩),hYleft⟩
