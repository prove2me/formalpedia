-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedIntervalTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:31:44.837553+00:00
-- url     : https://prove2.me/submissions/7c5f249c-1241-431b-a4f6-e84b77fa103e

import Theorems.hex_3e.hex_93.Thm_Renaud2019_Parisian_Bridges_intervalResolventTransfer
import Theorems.hex_6e.hex_25.Thm_Renaud2019_Parisian_Bridges_weightedKilledMeasureTransfer
import Theorems.hex_40.hex_8b.Thm_Renaud2019_Parisian_Bridges_chapterEightClocks
import Theorems.hex_9e.hex_66.Thm_Renaud2019_Parisian_Bridges_translateDensityWindow
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction L r W) (hmW : Measurable W)
    (a x d : ℝ) (hd : 0 ≤ d) (ha : 0 < a+d) (hxd : 0 ≤ x+d) (hxa : x ≤ a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let T := firstUp L x a
    let A := twoSidedExitDownTimeCorrected L (-(x+d))
    let c := W (x+d)/W (a+d)
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-r*(t:ℝ))) *
      (∫⁻ w, (if (t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X t w
        then F (x+L.X t w) else 0) ∂P) ∂positiveTimeLebesgue) =
        ∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (c*W (a-y)-W (x-y))*F y := by
  classical
  dsimp only
  let T := firstUp L x a
  let A := twoSidedExitDownTimeCorrected L (-(x+d))
  let v (z : ℝ≥0 × Ω) := (x+d)+L.X z.1 z.2
  let E : Set (ℝ≥0 × Ω) := {z | (z.1:ℝ≥0∞) < A z.2 ∧ (z.1:ℝ≥0∞) < T z.2}
  let δ (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-r*(t:ℝ)))
  let f (z : ℝ) := if 0 ≤ z-d then F (z-d) else 0
  let ρ (z : ℝ) := ENNReal.ofReal (killedIntervalDensity W (a+d) (x+d) z)
  have hc : a+d-(x+d) = a-x := by ring
  have hτ (w : Ω) : (tauPlus (shifted L.X (x+d)) (a+d) w : ℝ≥0∞) = T w ∧
      (tauMinus (shifted L.X (x+d)) 0 w : ℝ≥0∞) = A w := by
    obtain ⟨hu,hl⟩ := Bridges.chapterEightClocks L (x+d) (a+d) hxd (by linarith) w
    exact ⟨by simpa only [hc,T,firstUp,if_pos hxa] using hu,hl⟩
  have hv : Measurable v := measurable_const.add (chat04_levy_joint_time_state_measurable L)
  have ⟨hTm,hAm⟩ := chat03_both_named_passage_clocks_measurable L (-(x+d)) (a-x)
  have ht : Measurable T := by
    change Measurable (firstUp L x a)
    rw [show firstUp L x a = twoSidedExitUpTimeCorrected L (a-x) from
      funext (fun w => by simp [firstUp,hxa])]
    exact hTm
  have he : MeasurableSet E :=
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (hAm.comp measurable_snd)).inter
     (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (ht.comp measurable_snd))
  have hδ : Measurable δ := (measurable_const.mul measurable_subtype_coe).exp.ennreal_ofReal
  have hf : Measurable f := Measurable.ite ((measurable_id.sub_const d) measurableSet_Ici)
    (hF.comp (measurable_id.sub_const d)) measurable_const
  have hρ : Measurable ρ := by
    unfold ρ killedIntervalDensity
    exact (((measurable_const.mul (hmW.comp (measurable_const.sub measurable_id))).div_const _).sub
      (hmW.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  obtain ⟨U,hU,hDen⟩ := Bridges.intervalResolventTransfer L hL r hr W hW (a+d) (x+d) ha hxd (by linarith)
  letI : IsProbabilityMeasure P := L.isProbability
  letI : SFinite positiveTimeLebesgue := by unfold positiveTimeLebesgue; infer_instance
  have hμ (S : Set ℝ) (hS : MeasurableSet S) :
      U S = ∫⁻ t, δ t * P {w | (t,w) ∈ E ∧ v (t,w) ∈ S} ∂positiveTimeLebesgue := by
    rw [hU.2.2 S hS]
    apply lintegral_congr
    intro t
    have H : {w | (t : WithTop ℝ≥0) <
        min (tauMinus (shifted L.X (x+d)) 0 w) (tauPlus (shifted L.X (x+d)) (a+d) w) ∧
          shifted L.X (x+d) t w ∈ S} = {w | (t,w) ∈ E ∧ v (t,w) ∈ S} := by
      ext w
      dsimp only [E,v,shifted,mem_setOf_eq]
      have hLo := (hτ w).2
      have hUp := (hτ w).1
      change tauMinus (shifted L.X (x+d)) 0 w = (show WithTop ℝ≥0 from A w) at hLo
      change tauPlus (shifted L.X (x+d)) (a+d) w = (show WithTop ℝ≥0 from T w) at hUp
      have hf : (t : WithTop ℝ≥0) < min (tauMinus (shifted L.X (x+d)) 0 w)
          (tauPlus (shifted L.X (x+d)) (a+d) w) ↔
          (t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w := by
        rw [@lt_min_iff (WithTop ℝ≥0),hLo,hUp]
        rfl
      exact hf.and Iff.rfl
    rw [H]
  have hR := Bridges.weightedKilledMeasureTransfer positiveTimeLebesgue P v hv E he δ hδ U hμ f hf
  have hLhs : (∫⁻ t : ℝ≥0, δ t *
      (∫⁻ w, if (t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X t w then F (x+L.X t w) else 0 ∂P)
      ∂positiveTimeLebesgue) = ∫⁻ y, f y ∂U := by
    rw [← hR]
    apply lintegral_congr
    intro t
    have hm : MeasurableSet {w | (t,w) ∈ E} := (measurable_const.prodMk measurable_id) he
    rw [← lintegral_indicator hm]
    congr 1
    apply lintegral_congr
    intro w
    have hV : v (t,w)-d = x+L.X t w := by dsimp [v]; ring
    by_cases h : (t,w) ∈ E
    · have h' : (t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w := h
      rw [Set.indicator_of_mem (show w ∈ {w | (t,w) ∈ E} from h)]
      simp only [h',true_and,f,hV]
    · have h' : ¬((t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w) := h
      simp [h,h',← and_assoc]
  rw [hLhs, hDen, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  let g (y : ℝ) := ENNReal.ofReal (W (x+d)/W (a+d)*W (a-y)-W (x-y))*F y
  rw [← Bridges.translateDensityWindow a d hd g]
  apply lintegral_congr
  intro y
  have h₁ : a+d-y = a-(y-d) := by ring
  have h₂ : x+d-y = x-(y-d) := by ring
  by_cases hy : 0 ≤ y-d
  · simp only [Pi.mul_apply,f,if_pos hy,g,ρ,killedIntervalDensity,h₁,h₂]
    congr 3
    ring
  · simp only [Pi.mul_apply,f,if_neg hy,mul_zero]
