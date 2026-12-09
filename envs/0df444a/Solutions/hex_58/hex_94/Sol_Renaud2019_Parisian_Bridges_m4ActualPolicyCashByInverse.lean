-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ActualPolicyCashByInverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:04.211991+00:00
-- url     : https://prove2.me/submissions/85e8a814-3b43-4364-a543-4be5d9b30ca6

import Theorems.hex_68.hex_6b.Thm_Renaud2019_Parisian_Bridges_m4InverseCashChangeVariables
import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Turn the actual Parisian cash objective into a paid-level integral,
with the exact policy occupation discount at each genuine time of payout. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let T (ω : Ω) (y : ℝ) := ⨅ (t : ℝ≥0) (_ : y < rightLimit D t ω), (t:ℝ≥0∞)
    let W (ω : Ω) (t : ℝ≥0) := ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (riskProcess L x D) t ω).toReal))
    occupationPolicyValue L p q x D =
      ∫⁻ ω, (∫⁻ y in Ioi (0:ℝ), (if T ω y < ⊤ then W ω (T ω y).toNNReal else 0) ∂volume) ∂P := by
  dsimp only
  unfold occupationPolicyValue
  apply lintegral_congr
  intro ω
  let A (t : ℝ≥0) := rightLimit D t ω
  let U := riskProcess L x D
  let μ := (dividendMeasure D ω).restrict (Ici (0:ℝ))
  have hm : Monotone A := by
    intro s t hst
    apply le_csInf (Set.range_nonempty _)
    rintro z ⟨r,rfl⟩
    exact csInf_le ⟨D s ω,fun y ⟨v,hv⟩ => hv ▸ hD.1.2.1 ω v.2.le⟩
      ⟨⟨r,hst.trans_lt r.2⟩,rfl⟩
  have hc : ∀ t, ContinuousWithinAt A (Ici t) t :=
    dividendStrategy_rightLimit_rightContinuous D hD.1 ω
  have hμ0 : μ (Iio (0:ℝ)) = 0 := by
    change ((dividendMeasure D ω).restrict (Ici (0:ℝ))) (Iio (0:ℝ)) = 0
    rw [Measure.restrict_apply measurableSet_Iio]
    have h : Iio (0:ℝ) ∩ Ici 0 = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun u hu =>
        (not_le_of_gt (show u < 0 from hu.1)) (show 0 ≤ u from hu.2)
    rw [h,measure_empty]
  have hμC (t : ℝ≥0) : μ (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (A t) := by
    change ((dividendMeasure D ω).restrict (Ici (0:ℝ))) (Icc (0:ℝ) (t:ℝ)) = _
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr Icc_subset_Ici_self]
    exact avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD.1 ω t
  let W (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  have hU (ξ : Ω) : Measurable (fun t => U t ξ) :=
    (measurable_const.add ((chat04_levy_joint_time_state_measurable L).comp
      (measurable_id.prodMk measurable_const))).sub
      (hD.2.1.comp (measurable_id.prodMk measurable_const))
  have hW : Measurable W := (Bridges.m4ContinuousOccupationDiscount U hU p q ω).measurable
  refine Eq.trans ?_ (Bridges.m4InverseCashChangeVariables A hm hc μ hμ0 hμC W hW)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := dividendMeasure D ω) measurableSet_Ici] with t ht
  change 0 ≤ t at ht
  simp only [W,U,Real.coe_toNNReal _ ht]
