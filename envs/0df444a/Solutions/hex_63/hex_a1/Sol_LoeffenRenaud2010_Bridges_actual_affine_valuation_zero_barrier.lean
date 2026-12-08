-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_valuation_zero_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:17:39.050216+00:00
-- url     : https://prove2.me/submissions/793f6cd7-552c-4b9a-ab59-d500e23d0582

import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
import Theorems.hex_25.hex_38.Thm_LoeffenRenaud2010_lemma31
import Theorems.hex_bc.hex_9e.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_positive_barrier
import Theorems.hex_58.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_terminal_expectations_limit
import Theorems.hex_e4.hex_f1.Thm_LoeffenRenaud2010_Bridges_right_liminf_along_decreasing_sequence
import Theorems.hex_69.hex_74.Thm_LoeffenRenaud2010_Bridges_div_e_limit_of_positive_coes
import Theorems.hex_52.hex_3e.Thm_LoeffenRenaud2010_Bridges_affine_terminal_integral_split
import Theorems.hex_b3.hex_fb.Thm_LoeffenRenaud2010_Bridges_strategy_value_realize_finite_rewards
import Theorems.hex_75.hex_bf.Thm_LoeffenRenaud2010_Bridges_actual_avram_right_continuous_terminal_geometry
import Theorems.hex_d5.hex_cf.Thm_AvramDividend_Classical_scaleFunction_derivZeroPlus_nonneg
import Theorems.hex_58.hex_b1.Thm_AvramDividend_Classical_scale_deriv_zero_pos_of_normalized_monotone_and_W0
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K : ℝ)
    (hder : ∀ x : ℝ, 0 < x → 0 < deriv W x)
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0)) :
    LoeffenRenaud2010.admissible X 0 (barrierStrategy X 0 0) ∧
    LoeffenRenaud2010.strategyValue X q 0 S K (barrierStrategy X 0 0) =
      (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K 0 0 : EReal) := by
  let m := LoeffenRenaud2010.meanRate X
  let D (b : ℝ) := barrierStrategy X 0 b
  let T (b : ℝ) := ∫ w, LoeffenRenaud2010.discountedTerminal X q 0 S K (D b) w ∂P
  let d := derivZeroPlus W
  let A := LoeffenRenaud2010.A W q m S K
  have hData (b : ℝ) (hb : 0 ≤ b) :
      LoeffenRenaud2010.admissible X 0 (D b) ∧
      LoeffenRenaud2010.strategyValue X q 0 S K (D b) =
        ((divE (W 0) (scaleDeriv W b) + T b : ℝ) : EReal) := by
    obtain ⟨hD,hcash⟩ := Loeffen2008.Full.proposition_one X hX hcomplete q hq W hW hreg b 0 hb le_rfl
    have hg := LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry X 0 q le_rfl
      (D b) hD (fun w t => AvramDividend.Classical.barrierStrategy_right_continuous_of_le X 0 b hb w t)
    have hI := (LoeffenRenaud2010.lemma31 X hX hcomplete q hq W hW hreg hmean).2 b 0 le_rfl hb
    have hClock := AvramDividend.Classical.ruinTime_measurable X 0 (D b) hD.1
    have hAff := (LoeffenRenaud2010.Bridges.affine_terminal_integral_split X q 0 S K hq.le
      (D b) hClock hI).1
    have hCash := LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards X q 0 S K le_rfl
      (D b) (by rw [hcash]; exact ENNReal.ofReal_ne_top) hAff
    have hnon : 0 ≤ scaleDeriv W b := by
      by_cases he : b = 0
      · rw [scaleDeriv,if_pos he]
        exact AvramDividend.Classical.scaleFunction_derivZeroPlus_nonneg X q W hW
      · rw [scaleDeriv,if_neg he]
        exact EReal.coe_nonneg.mpr (hder b (lt_of_le_of_ne hb (Ne.symm he))).le
    have hnon' : 0 ≤ divE (W 0) (scaleDeriv W b) := by
      unfold divE
      split_ifs
      · rfl
      · exact div_nonneg (hW.2.1 0 le_rfl) (EReal.toReal_nonneg hnon)
    refine ⟨hg.1, ?_⟩
    rw [hCash,hcash]
    simp [AvramDividend.Classical.barrierValue,hb,ENNReal.toReal_ofReal hnon',T]
  obtain ⟨b,hb,hbpos,hbT,hbd⟩ := LoeffenRenaud2010.Bridges.right_liminf_along_decreasing_sequence
    (fun x => ((deriv W x : ℝ) : EReal))
  have hTL : Tendsto (fun n => T (b n)) atTop (𝓝 (T 0)) :=
    LoeffenRenaud2010.Bridges.actual_zero_cap_terminal_expectations_limit X q hq hmean S K
      b (fun n => (hbpos n).le) hb.antitone hbT
  have hTerm (n : ℕ) : T (b n) = S + (-(A (b n))*W 0) / deriv W (b n) := by
    have H := (LoeffenRenaud2010.Bridges.actual_affine_valuation_positive_barrier X hX hcomplete q φ hq hφ hr W hW hreg
      hmean S K (b n) 0 (hbpos n) le_rfl (hbpos n).le (hder _ (hbpos n))).2
    rw [(hData (b n) (hbpos n).le).2,EReal.coe_eq_coe_iff] at H
    simp [LoeffenRenaud2010.barrierValue,LoeffenRenaud2010.base,LoeffenRenaud2010.F,
      scaleDeriv,divE,(hbpos n).le,(hbpos n).ne',m,A] at H
    linear_combination H
  refine ⟨(hData 0 le_rfl).1,?_⟩
  rw [(hData 0 le_rfl).2,EReal.coe_eq_coe_iff]
  simp only [scaleDeriv, if_pos rfl]
  by_cases hzero : W 0 = 0
  · have H : T 0 = S := tendsto_nhds_unique hTL (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => by change S = T (b n); rw [hTerm,hzero]; simp))
    simp [H,LoeffenRenaud2010.barrierValue,LoeffenRenaud2010.base,hzero,divE]
  · have hw0 : 0 < W 0 := lt_of_le_of_ne (hW.2.1 0 le_rfl) (Ne.symm hzero)
    have hdp : 0 < d := AvramDividend.Classical.scale_deriv_zero_pos_of_normalized_monotone_and_W0
      W φ hφ hw0 hW.2.2.2.1 hmon
      (fun x hx => ((hreg.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)))
    have hbi : Tendsto b atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨hbT, ?_⟩
      filter_upwards [(tendsto_order.1 hbT).2 (1 : ℝ) zero_lt_one] with n hn
      exact ⟨(hbpos n).le,hn.le⟩
    have hcW := hW.2.2.1.mono (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
    have hi0 : IntervalIntegrable W volume 0 1 := hcW.intervalIntegrable_of_Icc zero_le_one
    have hiC : ContinuousOn (LoeffenRenaud2010.integratedScale W) (Icc 0 1) := by
      unfold LoeffenRenaud2010.integratedScale
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hi0 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    have hAc : ContinuousWithinAt A (Icc 0 1) 0 := by
      apply ContinuousOn.continuousWithinAt _ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      change ContinuousOn (fun x => K * (1 - m * W x + q * LoeffenRenaud2010.integratedScale W x) +
        (S*q) * W x) (Icc 0 1)
      exact (((continuousOn_const.sub (hcW.const_mul m)).add (hiC.const_mul q)).const_mul K).add
        (hcW.const_mul (S*q))
    have hN := ((hAc.tendsto.comp hbi).neg).mul_const (W 0)
    have hDlim := LoeffenRenaud2010.Bridges.div_e_limit_of_positive_coes
      (fun n => -(A (b n))*W 0) (fun n => deriv W (b n)) (-(A 0)*W 0) d hdp hN hbd
    have hEq : T 0 = S + divE (-(A 0)*W 0) d := tendsto_nhds_unique hTL
      ((hDlim.const_add S).congr' (Eventually.of_forall fun n => Eq.symm (hTerm n)))
    rw [hEq]
    simp [LoeffenRenaud2010.barrierValue,LoeffenRenaud2010.base,LoeffenRenaud2010.F,
      scaleDeriv,divE,m,A,d]
    split_ifs <;> ring
