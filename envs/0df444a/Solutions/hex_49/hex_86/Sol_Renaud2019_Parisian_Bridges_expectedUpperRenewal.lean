-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedUpperRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:24:10.097411+00:00
-- url     : https://prove2.me/submissions/5ea4f333-cb20-48a5-bc90-d4b558081ab0

import Theorems.hex_fc.hex_12.Thm_Renaud2019_Parisian_Bridges_actualPathDuhamel
import Theorems.hex_73.hex_65.Thm_Renaud2019_Parisian_Bridges_expectedParisianContinuation
import Theorems.hex_71.hex_e4.Thm_Renaud2019_Parisian_Bridges_upperKilledPotentialTest
import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q a : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L (p+q) W) (hV : IsScaleFunction L (p+q+1) V)
    (hmW : Measurable W) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ (∀ y, F y ≤ 1) ∧ (∀ x ≤ a, F x = killedUpValue L p q x a) ∧
      ∀ x ≤ a,
        let e := Real.exp (-phi L (p+q)*(a-x))
        F x = ENNReal.ofReal e + ENNReal.ofReal p *
          (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (e*W (a-y)-W (x-y))*F y) := by
  classical
  obtain ⟨F,G,hF,hG,hId,hBound,hPath,hRestart⟩ :=
    Bridges.expectedParisianContinuation L hL p q a hp.le hq
  let r := p+q
  have hr : 0 < r := add_pos_of_pos_of_nonneg hp hq
  refine ⟨F,hF,hBound,hId,?_⟩
  intro x hx
  dsimp only
  let T := firstUp L x a
  let X (z : ℝ≥0 × Ω) := L.X z.1 z.2
  let Y (z : ℝ≥0 × Ω) := x+X z
  let V' (z : ℝ≥0 × Ω) (u : ℝ≥0) := L.X (z.1+u) z.2-X z
  let C (z : ℝ≥0 × Ω) := if (z.1:ℝ≥0∞) < T z.2 ∧ 0 ≤ Y z then G (Y z,V' z) else 0
  let d (s : ℝ≥0) := ENNReal.ofReal (Real.exp (-r*(s:ℝ)))
  letI : IsProbabilityMeasure P := L.isProbability
  letI : SFinite positiveTimeLebesgue := by unfold positiveTimeLebesgue; infer_instance
  have hX : Measurable X := chat04_levy_joint_time_state_measurable L
  have hY : Measurable Y := measurable_const.add hX
  have hV' : Measurable V' := measurable_pi_lambda _ (fun u =>
    (hX.comp ((measurable_fst.add_const u).prodMk measurable_snd)).sub hX)
  have hT : Measurable T := by
    change Measurable (firstUp L x a)
    rw [show firstUp L x a = twoSidedExitUpTimeCorrected L (a-x) from
      funext (fun w => by simp [firstUp,hx])]
    exact (chat03_both_named_passage_clocks_measurable L 0 (a-x)).1
  have hC : Measurable C := Measurable.ite
    ((measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (hT.comp measurable_snd)).inter
      (measurableSet_le measurable_const hY)) (hG.comp (hY.prodMk hV')) measurable_const
  have hd : Measurable d := (measurable_const.mul measurable_subtype_coe).exp.ennreal_ofReal
  have hdC : Measurable (fun z : ℝ≥0 × Ω => d z.1*C z) := (hd.comp measurable_fst).mul hC
  have hdisc : Measurable (fun w => finiteDiscount r (T w)) := Measurable.ite
    (measurableSet_eq_fun hT measurable_const) measurable_const
    ((measurable_const.mul hT.ennreal_toReal).exp.ennreal_ofReal)
  have hRes : (∫⁻ w, ∫⁻ s, d s*C (s,w) ∂positiveTimeLebesgue ∂P) =
      ∫⁻ s, d s * (∫⁻ w, if (s:ℝ≥0∞) < T w ∧ 0 ≤ Y (s,w) then F (Y (s,w)) else 0 ∂P)
        ∂positiveTimeLebesgue := by
    rw [lintegral_lintegral_swap (by
      exact (hdC.comp measurable_swap).aemeasurable)]
    apply lintegral_congr
    intro s
    have hc : Measurable (fun w => C (s,w)) := hC.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hc]
    exact congrArg (fun z => d s*z) (hRestart x hx s)
  have hPathId (w : Ω) :
      G (x,fun u => L.X u w) = finiteDiscount r (T w) +
        ENNReal.ofReal p*(∫⁻ s,d s*C (s,w) ∂positiveTimeLebesgue) :=
    Bridges.actualPathDuhamel L p q a x hp.le hq hx w G hG hPath
  have hAct : F x = ∫⁻ w, G (x,fun u => L.X u w) ∂P := by
    rw [hId x hx,killedUpValue]
    apply lintegral_congr
    intro w
    have hh := hPath x (fun u => L.X u w) (L.rightCont w)
    have hTeq : (⨅ (t : ℝ≥0) (_ : a < x+L.X t w), (t : ℝ≥0∞)) = T w := by
      unfold T firstUp twoSidedExitUpTimeCorrected
      simp only [if_pos hx,sub_lt_iff_lt_add',add_comm x]
    rw [hTeq] at hh
    simpa only [T,negativeOccupation,ENNReal.coe_toNNReal_eq_toReal] using hh.symm
  have hmInt : Measurable (fun w => ∫⁻ s, d s*C (s,w) ∂positiveTimeLebesgue) :=
    (hdC.comp measurable_swap).lintegral_prod_right'
  calc
    F x = ∫⁻ w, finiteDiscount r (T w)+ENNReal.ofReal p*
        (∫⁻ s, d s*C (s,w) ∂positiveTimeLebesgue) ∂P := by
      rw [hAct]
      exact lintegral_congr hPathId
    _ = _ := by
      rw [lintegral_add_left hdisc, lintegral_const_mul _ hmInt, hRes]
      rw [(first_passage L hL r hr.le).2 x a hx]
      rw [Bridges.upperKilledPotentialTest L hL r hr W V hW hV hmW a x ha hx F hF hBound]
