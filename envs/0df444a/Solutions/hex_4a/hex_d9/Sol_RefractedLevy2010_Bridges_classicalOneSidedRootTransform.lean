-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalOneSidedRootTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:06.693756+00:00
-- url     : https://prove2.me/submissions/158f2150-f53d-48be-b298-63e1c6565904

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_63.Thm_RefractedLevy2010_Bridges_canonicalPathPushforward
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology
noncomputable section

private theorem upperEq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (upper U a ω : WithTop ℝ≥0) = tauPlus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (ha : 0 ≤ a) :
    Measurable (upper X.X a) ∧
      exitValue P q (upper X.X a) Set.univ = Real.exp (-p*a) := by
  let δ := @ite ℝ X.BoundedVariation (Classical.propDecidable _) (X.drift / 2) 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hB,h⟩)
      simp [Standing,δ,hB,half_pos hd,half_lt_self hd]
    · simp [Standing,δ,hB]
  obtain ⟨θ,hθ,hh⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hPos := hq.trans_lt (hh θ le_rfl).2
  obtain ⟨S,mS,Q,G,Y,hY,J,hJ,hQ,hJY⟩ := RefractedLevy2010.Bridges.canonicalPathPushforward X
  letI : MeasurableSpace S := mS
  letI := Y.isProbability
  have hYpos : 0 < Y.ψ θ := by rwa [hY]
  have hNA : ¬ ∀ᵐ w ∂Q, Antitone (fun t => Y.X t w) := by
    intro h
    have hb : ∀ᵐ w ∂Q, Real.exp (θ*Y.X 1 w) ≤ 1 := by
      filter_upwards [h] with w hw
      have he : Y.X 1 w ≤ Y.X 0 w := hw (show (0 : ℝ≥0) ≤ 1 by positivity)
      rw [Y.X_zero w] at he
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hθ) he)
    have he := integral_mono_ae (Y.laplace 1 θ (zero_le_one.trans hθ)).1 (integrable_const _) hb
    rw [(Y.laplace 1 θ (zero_le_one.trans hθ)).2] at he
    have hz : Real.exp (Y.ψ θ) ≤ 1 := by simpa [SpectrallyNegativeLevy.ψ] using he
    exact hYpos.not_ge (Real.exp_le_one_iff.mp hz)
  obtain ⟨D,hD,hLap⟩ := chapter_eight_source_model_of_avram Q G Y
    (avram_source_is_levy_process Q G Y)
    (rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont)
    hNA Y.ψ (fun _ _ => rfl)
  have hP : Phi Y.ψ q = p := by
    have H := hp
    rw [← hY] at H
    exact H.csSup_eq
  have hT := (sourceUpperPassageTransformV1 S Q D Y.ψ hLap).2 q hq a ha
  rw [hD,hP] at hT
  obtain ⟨hYm,_⟩ := strict_passage_extended_clocks_measurable Y.X a
    (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont
  have hclock (ω : Ω) : upper Y.X a (J ω) = upper X.X a ω := by
    simp only [upper,hJY]
  refine ⟨?_,?_⟩
  · have H : upper X.X a = (fun w => tauPlus Y.X a w) ∘ J := by
      funext ω
      exact (hclock ω).symm.trans (upperEq Y.X a (J ω))
    rw [H]
    exact hYm.comp hJ
  let g (w : S) := if upper Y.X a w < ∞ then
    Real.exp (-q*(upper Y.X a w).toReal) else 0
  have hG : Measurable g := by
    have hE : Measurable (upper Y.X a) := by
      rw [show upper Y.X a = (fun w => tauPlus Y.X a w) from funext (upperEq Y.X a)]
      exact hYm
    exact ((measurable_const.mul hE.ennreal_toReal).exp).ite (measurableSet_lt hE measurable_const)
      measurable_const
  have hEg : (∫ w, discountedAt q (tauPlus Y.X a w) ∂Q) = ∫ w,g w ∂Q := by
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [← upperEq Y.X a w]
    change discountedAt q (upper Y.X a w) =
      if upper Y.X a w < ∞ then Real.exp (-q*(upper Y.X a w).toReal) else 0
    by_cases h : upper Y.X a w = ⊤
    · rw [h,if_neg (lt_irrefl _)]
      rfl
    · lift upper Y.X a w to ℝ≥0 using h with u hu
      rw [if_pos ENNReal.coe_lt_top,ENNReal.coe_toReal]
      rfl
  rw [hEg,hQ,integral_map hJ.aemeasurable hG.aestronglyMeasurable] at hT
  rw [← hT]
  unfold exitValue
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp only [g,hclock,mem_univ,true_and]
