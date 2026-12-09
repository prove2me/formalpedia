-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.upperKilledPotentialTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:15:53.947776+00:00
-- url     : https://prove2.me/submissions/48ea4b70-70a8-435f-b9f4-3c8e8a6a3ccf

import Theorems.hex_64.hex_c4.Thm_Renaud2019_Parisian_Bridges_shiftedIntervalTest
import Theorems.hex_c5.hex_b1.Thm_Renaud2019_Parisian_Bridges_shiftedScaleRatioLimit
import Theorems.hex_d7.hex_17.Thm_Renaud2019_Parisian_Bridges_lowerExitClockExhaustion
import Theorems.hex_99.hex_1a.Thm_Renaud2019_Parisian_Bridges_killedTimeIntegralExhaustion
import Theorems.hex_0b.hex_f4.Thm_Renaud2019_Parisian_Bridges_densityCoefficientLimit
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
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (hmW : Measurable W) (a x : ℝ) (ha : 0 ≤ a) (hxa : x ≤ a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (hF1 : ∀ y, F y ≤ 1) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-r*(t:ℝ))) *
      (∫⁻ w, (if (t:ℝ≥0∞) < firstUp L x a w ∧ 0 ≤ x+L.X t w
        then F (x+L.X t w) else 0) ∂P) ∂positiveTimeLebesgue) =
        ∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal
          (Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y))*F y := by
  classical
  let c := max (-x) 0 + 1
  let B (n : ℕ) := twoSidedExitDownTimeCorrected L (-(x+c+n))
  let T := firstUp L x a
  let d (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-r*(t:ℝ)))
  let v (z : ℝ≥0 × Ω) := x+L.X z.1 z.2
  let g (z : ℝ≥0 × Ω) := if (z.1:ℝ≥0∞) < T z.2 ∧ 0 ≤ v z then F (v z) else 0
  let s (n : ℕ) := W (x+c+n)/W (a+c+n)
  let s₀ := Real.exp (-phi L r*(a-x))
  have hc : 0 < c := by unfold c; linarith [le_max_right (-x) (0:ℝ)]
  have hcx : 0 ≤ x+c := by unfold c; linarith [le_max_left (-x) (0:ℝ)]
  have hca : 0 < a+c := by linarith
  obtain ⟨hbM,hbO,hbC⟩ := Bridges.lowerExitClockExhaustion L x c
  obtain ⟨hs,hs1⟩ := Bridges.shiftedScaleRatioLimit L hL r hr W V hW hV a x c hxa hcx hca
  have ht : Measurable T := by
    change Measurable (firstUp L x a)
    rw [show firstUp L x a = twoSidedExitUpTimeCorrected L (a-x) from
      funext (fun w => by simp [firstUp,hxa])]
    exact (chat03_both_named_passage_clocks_measurable L 0 (a-x)).1
  have hv : Measurable v := measurable_const.add (chat04_levy_joint_time_state_measurable L)
  have hg : Measurable g := Measurable.ite
    ((measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (ht.comp measurable_snd)).inter
      (measurableSet_le measurable_const hv)) (hF.comp hv) measurable_const
  have hd : Measurable d := (measurable_const.mul measurable_subtype_coe).exp.ennreal_ofReal
  letI : IsProbabilityMeasure P := L.isProbability
  have h1 := Bridges.killedTimeIntegralExhaustion P positiveTimeLebesgue B hbM hbO hbC g hg d hd
  let μ := (volume : Measure ℝ).restrict (Icc 0 a)
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Icc 0 a) from rfl, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let C₁ := fun y : ℝ => W (a-y)
  let C₂ := fun y : ℝ => W (x-y)
  have hgB : ∀ᵐ y ∂μ, 0 ≤ C₁ y ∧ C₁ y ≤ W a ∧ 0 ≤ C₂ y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    have H (z : ℝ) : 0 ≤ W z := by
      by_cases hz : 0 ≤ z
      · exact hW.2.1 z hz
      · rw [hW.1 z (lt_of_not_ge hz)]
    exact ⟨H _, hW.2.2.2.1 (sub_nonneg.mpr hy.2) ha (by linarith [hy.1]), H _⟩
  have h2 := Bridges.densityCoefficientLimit μ C₁ C₂
    (hmW.comp (measurable_const.sub measurable_id)) (hmW.comp (measurable_const.sub measurable_id))
    F hF (Eventually.of_forall hF1) (W a) hgB s s₀ hs hs1
  have he (n : ℕ) : (∫⁻ t, d t *
      (∫⁻ w, if (t:ℝ≥0∞) < B n w then g (t,w) else 0 ∂P) ∂positiveTimeLebesgue) =
      ∫⁻ y, ENNReal.ofReal (s n*C₁ y-C₂ y)*F y ∂μ := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have H := Bridges.shiftedIntervalTest L hL r hr W hW hmW a x (c+n)
      (by linarith) (by linarith) (by linarith) hxa F hF
    refine Eq.trans ?_ (by simpa only [s,μ,C₁,C₂,← add_assoc] using H)
    apply lintegral_congr
    intro t
    congr 1
    apply lintegral_congr
    intro w
    change (if (t:ℝ≥0∞) < B n w then
      (if (t:ℝ≥0∞) < T w ∧ 0 ≤ v (t,w) then F (v (t,w)) else 0) else 0) =
      if (t:ℝ≥0∞) < B n w ∧ (t:ℝ≥0∞) < T w ∧ 0 ≤ v (t,w) then F (v (t,w)) else 0
    by_cases h : (t:ℝ≥0∞) < B n w <;> simp only [h, if_true, if_false, true_and, false_and]
  exact tendsto_nhds_unique (h1.congr he) h2
