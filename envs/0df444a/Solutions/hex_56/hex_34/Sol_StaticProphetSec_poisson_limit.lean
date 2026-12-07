-- Prove2me | solution 1 for StaticProphetSec.poisson_limit
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T19:23:23.50066+00:00
-- url     : https://prove2.me/submissions/85920b4b-bfb0-4cbd-82b2-4bcfcd550911

import Mathlib
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE

open Filter Topology
open scoped NNReal

private lemma pbPMF_const (n : ℕ) (r : ℝ) (j : ℕ) :
    CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => r) Finset.univ j =
      (Nat.choose n j : ℝ) * r ^ j * (1 - r) ^ (n - j) := by
  unfold CommitteeVoting.SingleVoter.pbPMF CommitteeVoting.SingleVoter.pbWeight
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (∏ _i ∈ A, r) * (∏ _i ∈ Finset.univ \ A, (1 - r)) = r ^ j * (1 - r) ^ (n - j) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.prod_const, Finset.prod_const, hA.2, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma pbPMF_const_nonneg (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    0 ≤ CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => r) Finset.univ j := by
  rw [pbPMF_const]
  have : 0 ≤ 1 - r := by linarith
  positivity

private lemma pbPMF_const_sum (n : ℕ) (r : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
      CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => r) Finset.univ j = 1 := by
  have h := add_pow r (1 - r) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [pbPMF_const]
  ring

private lemma tendsto_pbPMF_poisson (k j : ℕ) :
    Tendsto (fun n : ℕ =>
      CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j)
      atTop (𝓝 ((ProbabilityTheory.poissonMeasure (k : ℝ≥0)).real {j})) := by
  have hmul : Tendsto (fun n : ℕ => (n : ℝ) * ((k : ℝ) / (n : ℝ))) atTop (𝓝 (k : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn']
  have hlim := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j hmul
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  simp only [NNReal.coe_natCast]
  refine hlim.congr fun n => ?_
  rw [pbPMF_const]

theorem solution (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℝ) (hf : ∃ C : ℝ, ∀ d, |f d| ≤ C) :
    Tendsto (fun n : ℕ => StaticProphetSec.pbE f (fun _ : Fin n => (k : ℝ) / (n : ℝ))) atTop
      (𝓝 (StaticProphetSec.poisE f (k : ℝ≥0))) := by
  rcases hf with ⟨C0, hC0⟩
  set C : ℝ := max C0 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfC : ∀ d, |f d| ≤ C := fun d => (hC0 d).trans (le_max_left _ _)
  set p_pois : ℕ → ℝ := fun j => (ProbabilityTheory.poissonMeasure (k : ℝ≥0)).real {j}
  have hp_pois_nn : ∀ j, 0 ≤ p_pois j := fun j => by
    dsimp [p_pois]; exact MeasureTheory.measureReal_nonneg
  have hp_pois_sum : HasSum p_pois 1 := by
    have h1 := ProbabilityTheory.hasSum_one_poissonMeasure (k : ℝ≥0)
    refine h1.congr_fun fun j => ?_
    dsimp [p_pois]
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
  have hfp_summable : Summable (fun j : ℕ => f j * p_pois j) := by
    refine Summable.of_norm_bounded (g := fun j => C * p_pois j) (hp_pois_sum.summable.mul_left C) ?_
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_pois_nn j)]
    exact mul_le_mul_of_nonneg_right (hfC j) (hp_pois_nn j)
  have hpt : ∀ j : ℕ, Tendsto
      (fun n : ℕ => CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j)
      atTop (𝓝 (p_pois j)) := fun j => tendsto_pbPMF_poisson k j
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (4 * C)
  have hδ : 0 < δ := by positivity
  have htail : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, p_pois j) atTop (𝓝 1) :=
    hp_pois_sum.tendsto_sum_nat
  rcases (Metric.tendsto_atTop.mp htail) δ hδ with ⟨M, hM⟩
  have hM_bound : 1 - ∑ j ∈ Finset.range M, p_pois j < δ := by
    have h := hM M le_rfl
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hfin_err : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range M,
        |CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j -
          p_pois j|)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range M, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ => ?_
    have := (hpt j).sub (tendsto_const_nhds (x := p_pois j))
    rw [sub_self] at this
    simpa using this.abs
  rcases (Metric.tendsto_atTop.mp hfin_err) δ hδ with ⟨N0, hN0⟩
  refine ⟨max N0 (max M k), fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans ((le_max_left M k).trans (le_max_right N0 _)) hn
  have hnk : k ≤ n := le_trans ((le_max_right M k).trans (le_max_right N0 _)) hn
  have hr0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hr1 : (k : ℝ) / (n : ℝ) ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hk hnk
      positivity
    rw [div_le_one hn_pos]; exact_mod_cast hnk
  set pn : ℕ → ℝ := fun j =>
    CommitteeVoting.SingleVoter.pbPMF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j
  have hpn_nn : ∀ j, 0 ≤ pn j := fun j => pbPMF_const_nonneg n _ hr0 hr1 j
  have hpn_sum : ∑ j ∈ Finset.range (n + 1), pn j = 1 := pbPMF_const_sum n _
  have herr_lt : ∑ j ∈ Finset.range M, |pn j - p_pois j| < δ := by
    have h := hN0 n hnN0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)] at h
    exact h
  have hsplit_n : StaticProphetSec.pbE f (fun _ : Fin n => (k : ℝ) / (n : ℝ)) =
      ∑ j ∈ Finset.range M, f j * pn j +
      ∑ j ∈ Finset.Ico M (n + 1), f j * pn j := by
    unfold StaticProphetSec.pbE
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ n + 1)]
  have hsplit_p : StaticProphetSec.poisE f (k : ℝ≥0) =
      ∑ j ∈ Finset.range M, f j * p_pois j +
      ∑' j : ℕ, f (j + M) * p_pois (j + M) := by
    unfold StaticProphetSec.poisE
    exact (hfp_summable.sum_add_tsum_nat_add M).symm
  have htail_p_eq : ∑' j : ℕ, p_pois (j + M) = 1 - ∑ j ∈ Finset.range M, p_pois j := by
    have h := hp_pois_sum.summable.sum_add_tsum_nat_add M
    rw [hp_pois_sum.tsum_eq] at h
    linarith
  have htail_p_abs : |∑' j : ℕ, f (j + M) * p_pois (j + M)| ≤
      C * (1 - ∑ j ∈ Finset.range M, p_pois j) := by
    rw [← htail_p_eq, ← tsum_mul_left]
    have hs1 : Summable (fun j : ℕ => f (j + M) * p_pois (j + M)) :=
      (summable_nat_add_iff M).mpr hfp_summable
    have hs2 : Summable (fun j : ℕ => C * p_pois (j + M)) :=
      ((summable_nat_add_iff M).mpr hp_pois_sum.summable).mul_left C
    calc |∑' j : ℕ, f (j + M) * p_pois (j + M)|
        ≤ ∑' j : ℕ, |f (j + M) * p_pois (j + M)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' j : ℕ, C * p_pois (j + M) := by
          refine hs1.norm.tsum_le_tsum (fun j => ?_) hs2
          rw [abs_mul, abs_of_nonneg (hp_pois_nn _)]
          exact mul_le_mul_of_nonneg_right (hfC _) (hp_pois_nn _)
  have htail_n_eq : ∑ j ∈ Finset.Ico M (n + 1), pn j = 1 - ∑ j ∈ Finset.range M, pn j := by
    have := Finset.sum_range_add_sum_Ico pn (by omega : M ≤ n + 1)
    linarith [hpn_sum]
  have htail_n_abs : |∑ j ∈ Finset.Ico M (n + 1), f j * pn j| ≤
      C * (1 - ∑ j ∈ Finset.range M, pn j) := by
    rw [← htail_n_eq, Finset.mul_sum]
    calc |∑ j ∈ Finset.Ico M (n + 1), f j * pn j|
        ≤ ∑ j ∈ Finset.Ico M (n + 1), |f j * pn j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico M (n + 1), C * pn j := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (hpn_nn j)]
          exact mul_le_mul_of_nonneg_right (hfC j) (hpn_nn j)
  have hprefix_abs : |∑ j ∈ Finset.range M, f j * pn j - ∑ j ∈ Finset.range M, f j * p_pois j| ≤
      C * ∑ j ∈ Finset.range M, |pn j - p_pois j| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc |∑ j ∈ Finset.range M, (f j * pn j - f j * p_pois j)|
        ≤ ∑ j ∈ Finset.range M, |f j * pn j - f j * p_pois j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M, C * |pn j - p_pois j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hfC j) (abs_nonneg _)
  have hsum_diff : |∑ j ∈ Finset.range M, pn j - ∑ j ∈ Finset.range M, p_pois j| ≤
      ∑ j ∈ Finset.range M, |pn j - p_pois j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htail_n_bound : 1 - ∑ j ∈ Finset.range M, pn j < 2 * δ := by
    have h1 := (abs_le.mp hsum_diff).1
    linarith
  rw [Real.dist_eq, hsplit_n, hsplit_p]
  have htri :
      |(∑ j ∈ Finset.range M, f j * pn j + ∑ j ∈ Finset.Ico M (n + 1), f j * pn j) -
        (∑ j ∈ Finset.range M, f j * p_pois j + ∑' j : ℕ, f (j + M) * p_pois (j + M))| ≤
      |∑ j ∈ Finset.range M, f j * pn j - ∑ j ∈ Finset.range M, f j * p_pois j| +
      |∑ j ∈ Finset.Ico M (n + 1), f j * pn j| +
      |∑' j : ℕ, f (j + M) * p_pois (j + M)| := by
    set A := ∑ j ∈ Finset.range M, f j * pn j - ∑ j ∈ Finset.range M, f j * p_pois j
    set B := ∑ j ∈ Finset.Ico M (n + 1), f j * pn j
    set D := ∑' j : ℕ, f (j + M) * p_pois (j + M)
    have heq : (∑ j ∈ Finset.range M, f j * pn j + B) -
        (∑ j ∈ Finset.range M, f j * p_pois j + D) = (A + B) - D := by dsimp [A]; ring
    rw [heq]
    calc |(A + B) - D| ≤ |A + B| + |D| := abs_sub _ _
      _ ≤ (|A| + |B|) + |D| := by linarith [abs_add_le A B]
      _ = |A| + |B| + |D| := by ring
  have h4C : C * (4 * δ) = ε := by dsimp [δ]; field_simp [ne_of_gt hC_pos]
  nlinarith
