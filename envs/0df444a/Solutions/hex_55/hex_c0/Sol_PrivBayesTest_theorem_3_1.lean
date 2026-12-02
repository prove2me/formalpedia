-- Prove2me | solution 1 for PrivBayesTest.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:56:43.968721+00:00
-- url     : https://prove2.me/submissions/4b0cf22c-cbd3-4fc6-ac37-d1b123322898
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c3.hex_c7.Def_PrivBayesTest_errExp
import Definitions.hex_51.hex_45.Def_PrivBayesTest_privChernoff
import Theorems.hex_15.hex_e5.Thm_PrivBayesTest_theorem_1_3
import Theorems.hex_f4.hex_02.Thm_PrivBayesTest_lemma_3_2
import Theorems.hex_15.hex_a8.Thm_PrivBayesTest_lemma_3_3

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace PrivBayesTest.Dev.T31

/-- (1/n)((n-1)C - log n) → C for C ≥ 0 in EReal. -/
lemma lowerSeq_tendsto (C : EReal) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ((((n : ℝ) - 1 : ℝ) : EReal) * C - ((Real.log n : ℝ) : EReal))) atTop (𝓝 C) := by
  induction C using EReal.rec with
  | bot => simp at hC
  | top =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have h1 : ((((n : ℝ) - 1 : ℝ) : EReal) * ⊤ : EReal) = ⊤ :=
      EReal.coe_mul_top_of_pos (by linarith)
    rw [h1, EReal.top_sub_coe]
    exact (EReal.coe_mul_top_of_pos (by positivity)).symm
  | coe c =>
    have hc : 0 ≤ c := by exact_mod_cast hC
    have key : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * (((n : ℝ) - 1) * c - Real.log n))) atTop (𝓝 c) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ => c - c * (n : ℝ)⁻¹ - Real.log n / n) atTop (𝓝 (c - c * 0 - 0)) :=
        (tendsto_const_nhds.sub (h1.const_mul c)).sub h2
      simp only [mul_zero, sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have := EReal.tendsto_coe.2 key
    refine this.congr ?_
    intro n
    push_cast
    rfl

end PrivBayesTest.Dev.T31

namespace PrivBayesTest

theorem chk_theorem_3_1 {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (π₀ π₁ : ℝ) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπ : π₀ + π₁ = 1) :
    Tendsto (chernoffSeq ε P Q) atTop (𝓝 (privChernoff ε P Q)) ∧
      Tendsto (errExp ε P Q π₀ π₁) atTop (𝓝 (privChernoff ε P Q)) := by
  obtain ⟨h1a, h1b⟩ := theorem_1_3 ε hε P Q
  have hC0 : (0 : EReal) ≤ privChernoff ε P Q := by
    rw [h1a]
    refine le_iSup₂_of_le (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ?_
    exact EReal.coe_ennreal_nonneg _
  refine ⟨by rw [h1a]; exact h1b, ?_⟩
  set C := privChernoff ε P Q with hCdef
  -- lower bound
  have hlow : C ≤ liminf (errExp ε P Q π₀ π₁) atTop := by
    have hT := Dev.T31.lowerSeq_tendsto C hC0
    rw [← hT.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨κ, hκm, hκ, hle⟩ := lemma_3_3 ε hε P Q π₀ π₁ hπ₀ hπ₁ hπ n hn
    unfold errExp
    refine le_trans ?_ (le_iSup₂_of_le κ hκm (le_iSup_of_le hκ le_rfl))
    exact mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 (by positivity))
  -- upper bound
  have hup : limsup (errExp ε P Q π₀ π₁) atTop ≤ C := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨C', hC1, hC2⟩ := exists_between hcon
    have hfreq : ∃ᶠ n in atTop, C' < errExp ε P Q π₀ π₁ n :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hC2
    have hex : ∀ n : ℕ, ∃ κ : Kernel (Fin n → X) Bool, IsMarkovKernel κ ∧
        PrivLearn.Generic.IsDP (fun z => κ z) ε ∧
        (C' < errExp ε P Q π₀ π₁ n → C' < (((n : ℝ)⁻¹ : ℝ) : EReal) * -ENNReal.log (bayesRisk P Q π₀ π₁ κ)) := by
      intro n
      by_cases h : C' < errExp ε P Q π₀ π₁ n
      · unfold errExp at h
        rw [lt_iSup_iff] at h
        obtain ⟨κ, h⟩ := h
        rw [lt_iSup_iff] at h
        obtain ⟨hm, h⟩ := h
        rw [lt_iSup_iff] at h
        obtain ⟨hd, h⟩ := h
        exact ⟨κ, hm, hd, fun _ => h⟩
      · refine ⟨Kernel.const _ (Measure.dirac true), inferInstance, ?_, fun h' => absurd h' h⟩
        intro z z' _ S _
        simp only [Kernel.const_apply]
        exact le_mul_of_one_le_left (zero_le) (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le))
    choose κ hκm hκ hκv using hex
    have h32 := lemma_3_2 ε hε P Q π₀ π₁ hπ₀ hπ₁ hπ κ hκm hκ
    have : C' ≤ limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * -ENNReal.log (bayesRisk P Q π₀ π₁ (κ n))) atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      exact hfreq.mono fun n hn => (hκv n hn).le
    exact absurd (lt_of_le_of_lt (this.trans h32) hC1) (lt_irrefl _)
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_theorem_3_1 := @PrivBayesTest.chk_theorem_3_1
