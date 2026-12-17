-- Prove2me | solution 1 for BKMultiUnit.endpoint_high_supply_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:15:40.636135+00:00
-- url     : https://prove2.me/submissions/c8e526b4-6d08-4f99-93cc-cd28c3fa7880

import Definitions.hex_7d.hex_c6.Def_matrix_completion_fixed_cardinality
import Mathlib

open MatrixCompletion Finset Set Filter
open scoped Topology

private lemma mass_nonneg (n j : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ binomialCardinalityProb n j p := by
  have := hp.1; have := sub_nonneg.mpr hp.2; unfold binomialCardinalityProb; positivity

private lemma mass_sum (n : ℕ) (p : ℝ) : ∑ j ∈ range (n+1), binomialCardinalityProb n j p = 1 := by
  have H := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at H
  rw [H]
  exact sum_congr rfl fun j _ => by unfold binomialCardinalityProb; ring

private lemma mass_step (n j : ℕ) {p d p₀ ρ : ℝ} (hp : p ∈ Icc p₀ 1) (hp₀ : 0 < p₀)
    (hd : d < 1) (hρ : 0 ≤ ρ) (hr : d*(1-p₀) ≤ ρ*(1-d)*p₀)
    (hj : (j:ℝ)+1 ≤ d*n) :
    binomialCardinalityProb n j p ≤ ρ*binomialCardinalityProb n (j+1) p := by
  have hjn : j < n := by
    have := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    exact_mod_cast (by linarith : (j:ℝ)<n)
  have hpos : 0 < ((n:ℝ)-j)*p := mul_pos (sub_pos.mpr (by exact_mod_cast hjn)) (hp₀.trans_le hp.1)
  have hC : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    have H := Nat.choose_succ_right_eq n j
    simpa [Nat.cast_mul,Nat.cast_sub hjn.le] using congrArg (fun k : ℕ => (k:ℝ)) H
  have he : binomialCardinalityProb n j p * (((n:ℝ)-j)*p) =
      binomialCardinalityProb n (j+1) p * (((j:ℝ)+1)*(1-p)) := by
    simp only [binomialCardinalityProb,pow_succ]
    conv_lhs => rw [show n-j=(n-(j+1))+1 by omega,pow_succ]
    linear_combination (norm := ring_nf) - (p^j*(1-p)^(n-(j+1))*p*(1-p))*hC
  have h1 : ((j:ℝ)+1)*(1-p) ≤ ρ*(((n:ℝ)-j)*p) := calc
    _ ≤ (d*n)*(1-p₀) := mul_le_mul hj (by linarith [hp.1]) (sub_nonneg.mpr hp.2) (by linarith [Nat.cast_nonneg j (α := ℝ)])
    _ ≤ (ρ*(1-d)*p₀)*n := by nlinarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    _ ≤ ρ*(((n:ℝ)-j)*p) := by
      have hdj : (1-d)*(n:ℝ) ≤ n-j := by linarith
      have H := mul_le_mul hdj hp.1 hp₀.le (sub_nonneg.mpr (by exact_mod_cast hjn.le : (j:ℝ) ≤ n))
      nlinarith only [mul_le_mul_of_nonneg_left H hρ]
  apply le_of_mul_le_mul_right _ hpos
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (mass_nonneg n (j+1) ⟨hp₀.le.trans hp.1,hp.2⟩)]

private lemma cdf_shift (n s D : ℕ) {p ρ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hstep : ∀ j < s+D, binomialCardinalityProb n j p ≤ ρ*binomialCardinalityProb n (j+1) p) :
    binomialLowerTailProb n s p ≤ ρ^D*binomialLowerTailProb n (s+D) p := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h := ih (fun j hj => hstep j (by omega))
    have hs : binomialLowerTailProb n (s+D) p ≤ ρ*binomialLowerTailProb n (s+D+1) p := by
      unfold binomialLowerTailProb
      calc
        _ ≤ ∑ j ∈ range (s+D+1), ρ*binomialCardinalityProb n (j+1) p :=
          sum_le_sum fun j hj => hstep j (by have := mem_range.mp hj; omega)
        _ ≤ _ := by
          rw [← mul_sum,sum_range_succ' (f := fun j => binomialCardinalityProb n j p) (n := s+D+1)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_nonneg _ _ hp)) hρ
    exact h.trans (by simpa [pow_succ,mul_assoc,Nat.add_assoc] using mul_le_mul_of_nonneg_left hs (pow_nonneg hρ D))

private lemma alloc_gap (m n j : ℕ) (hjm : j ≤ m) (hmn : m ≤ n) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∑ i ∈ range (n+1), (min m i:ℕ)*binomialCardinalityProb n i p) ≤
    (m:ℝ) - ((m:ℝ)-j)*binomialLowerTailProb n j p := by
  have hind : (∑ i ∈ range (n+1), if i ≤ j then binomialCardinalityProb n i p else 0) = binomialLowerTailProb n j p := by
    rw [← sum_filter]; congr 1
    ext k; simp; omega
  have hg := sum_le_sum (s := range (n+1)) (fun i _ =>
    show ((min m i:ℕ):ℝ)*binomialCardinalityProb n i p ≤
      (m:ℝ)*binomialCardinalityProb n i p - ((m:ℝ)-j)*(if i ≤ j then binomialCardinalityProb n i p else 0) by
      by_cases hi : i ≤ j
      · rw [if_pos hi,Nat.min_eq_right (hi.trans hjm)]
        nlinarith only [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hi) (mass_nonneg n i hp)]
      · rw [if_neg hi,mul_zero,sub_zero]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left m i) (mass_nonneg _ _ hp))
  simpa only [sum_sub_distrib,← mul_sum,mass_sum,mul_one,hind] using hg

theorem solution {α σ p₀ Γ : ℝ} (hσ : 0 < σ) (hσα : σ < α) (hp₀ : σ < p₀) (hp₁ : p₀ ≤ 1)
    (hΓ : 0 ≤ Γ) (m s : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 α))
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hn : ∀ᶠ n in atTop, m n ≤ n ∧ Γ*(m n:ℝ) ≤ s n) :
    ∀ᶠ n in atTop, ∀ p ∈ Icc p₀ 1,
      Γ*(∑ j ∈ range (n+1), (min (m n) j:ℕ)*binomialCardinalityProb n j p) ≤
        (s n:ℝ)*(1-binomialLowerTailProb n (s n) p) := by
  obtain ⟨d,hsd,hd⟩ := exists_between (lt_min hσα hp₀)
  have hda := hd.trans_le (min_le_left ..)
  have hdp := hd.trans_le (min_le_right ..)
  have hd1 := hdp.trans_le hp₁
  let ρ := d*(1-p₀)/((1-d)*p₀)
  have hden : 0 < (1-d)*p₀ := mul_pos (sub_pos.mpr hd1) (hσ.trans hp₀)
  have hρ : 0 ≤ ρ := div_nonneg (mul_nonneg (hσ.trans hsd).le (sub_nonneg.mpr hp₁)) hden.le
  have hρ1 : ρ < 1 := (div_lt_one hden).mpr (by nlinarith only [hdp])
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (show 0 < (α-d)/2 by linarith) hρ1
  have hDn : Tendsto (fun n : ℕ => (D:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hsn : Tendsto (fun n : ℕ => ((s n+D:ℕ):ℝ)/n) atTop (𝓝 σ) := by
    simpa [Nat.cast_add,add_div] using hs.add hDn
  have hg : Tendsto (fun n : ℕ => ((m n:ℝ)-d*n)/n) atTop (𝓝 (α-d)) := by
    apply (hm.sub tendsto_const_nhds).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
    field_simp [show (n:ℝ) ≠ 0 by positivity]
  filter_upwards [hn,hsn.eventually_lt_const hsd,hg.eventually_const_lt (by linarith : (α-d)/2 < α-d),eventually_gt_atTop (0:ℕ)] with n hn' hds hdiff hpos
  intro p hp
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hpos
  have hds' := (div_lt_iff₀ hn0).mp hds
  have hdiff' := (lt_div_iff₀ hn0).mp hdiff
  have hjm : s n+D ≤ m n := by
    suffices H : ((s n+D:ℕ):ℝ) ≤ (m n:ℝ) by exact_mod_cast H
    linarith [mul_pos (by linarith : 0 < (α-d)/2) hn0]
  have hpp : p ∈ Icc (0:ℝ) 1 := ⟨(hσ.trans hp₀).le.trans hp.1,hp.2⟩
  have ht := cdf_shift n (s n) D hpp hρ (fun j hj => mass_step n j hp (hσ.trans hp₀) hd1 hρ (by dsimp [ρ]; rw [mul_assoc,div_mul_cancel₀ _ hden.ne']) (by
    have hh : ((j+1:ℕ):ℝ) ≤ (s n+D:ℕ) := by exact_mod_cast hj
    push_cast at hh hds'; linarith))
  have hgap := alloc_gap _ _ _ hjm hn'.1 hpp
  have htail : 0 ≤ binomialLowerTailProb n (s n+D) p := sum_nonneg fun j _ => mass_nonneg _ _ hpp
  have hmB : (m n:ℝ)*ρ^D ≤ (m n:ℝ)-(s n+D:ℕ) := by
    have hmn : (m n:ℝ) ≤ n := by exact_mod_cast hn'.1
    nlinarith only [mul_le_mul_of_nonneg_right hmn (pow_nonneg hρ D),mul_le_mul_of_nonneg_right hD.le hn0.le,hdiff',hds']
  have hle : (∑ j ∈ range (n+1), (min (m n) j:ℕ)*binomialCardinalityProb n j p) ≤
      (m n:ℝ)*(1-binomialLowerTailProb n (s n) p) := by
    nlinarith only [hgap,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (m n):0 ≤ (m n:ℝ)),mul_le_mul_of_nonneg_right hmB htail]
  have hc : binomialLowerTailProb n (s n) p ≤ 1 := by
    rw [← mass_sum n p]; apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => mass_nonneg _ _ hpp)
  exact (mul_le_mul_of_nonneg_left hle hΓ).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn'.2 (sub_nonneg.mpr hc))
