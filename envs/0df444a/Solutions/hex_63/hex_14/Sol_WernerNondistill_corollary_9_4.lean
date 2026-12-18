-- Prove2me | solution 1 for WernerNondistill.corollary_9_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:45:45.753904+00:00
-- url     : https://prove2.me/submissions/4f00acf2-5fbd-4bd9-ab78-5b249cd653af

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Theorems.hex_f1.hex_0a.Thm_WernerNondistill_eta_asymptotics
import Theorems.hex_a9.hex_75.Thm_WernerNondistill_eq_87
import Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 9.4, p. 18: "(Asymptotics). Let `φ = (1 + √5)/2`. Then
`lim_{k→∞} k γ_k = arsinh(1/2) = log φ` (93)."
-/

open Matrix
open Filter Topology

open WernerNondistill

/-- `p_k` is continuous. -/
private lemma pPoly_continuous' (k : ℕ) : Continuous (pPoly k) := by
  unfold pPoly
  split_ifs <;> fun_prop

/-- `p_k(0) = 1` for `k ≥ 2`. -/
private lemma pPoly_zero' (k : ℕ) (hk : 2 ≤ k) : pPoly k 0 = 1 := by
  unfold pPoly
  have hsum : ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd,
      (k.choose j : ℝ) * (2 * (0:ℝ) ^ j + (0:ℝ) ^ (k - j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [zero_pow (by omega : j ≠ 0), zero_pow (by omega : k - j ≠ 0)]
    ring
  have hk0 : (0:ℝ) ^ k = 0 := zero_pow (by omega)
  have hk2 : (0:ℝ) ^ (k / 2) = 0 := zero_pow (by omega)
  split_ifs with h1 h2
  · simp
  · rw [hsum, hk0, hk2]; ring
  · rw [hsum, hk0]; ring

/-- If `p_k(b) < 0` for some `b ∈ (0, 1/2]` then `γ_k < b`. -/
private lemma gamma_lt' (k : ℕ) (hk : 2 ≤ k) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hp : pPoly k b < 0) : gamma k < b := by
  obtain ⟨⟨a0, _, huniq⟩, hgam, hpgam⟩ := gamma_well_defined k hk
  have hc : ContinuousOn (pPoly k) (Set.Icc 0 b) := (pPoly_continuous' k).continuousOn
  obtain ⟨c, hc', hpc⟩ : ∃ c ∈ Set.Icc (0:ℝ) b, pPoly k c = 0 := by
    have := intermediate_value_Icc' hb0.le hc
    exact this ⟨hp.le, by rw [pPoly_zero' k hk]; norm_num⟩
  have hc0 : 0 < c := by
    rcases hc'.1.lt_or_eq with h | h
    · exact h
    · subst h; rw [pPoly_zero' k hk] at hpc; norm_num at hpc
  have hcb : c < b := by
    rcases hc'.2.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  have hcmem : c ∈ Set.Ioc (0:ℝ) (1 / 2) := ⟨hc0, by linarith⟩
  have h1 : c = a0 := huniq c ⟨hcmem, hpc⟩
  have h2 : gamma k = a0 := huniq (gamma k) ⟨hgam, hpgam⟩
  rw [h2, ← h1]; exact hcb

/-- The gap `p_k − r_k` of Eq. (87) is at most `3 · 2^k a^{⌊k/2⌋}` on `[0, 1]`. -/
private lemma gap_le' (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    pPoly k a - rPoly k a ≤ 3 * 2 ^ k * a ^ (k / 2) := by
  rw [(eq_87 k hk).1 a]
  have hpk : a ^ k ≤ a ^ (k / 2) := pow_le_pow_of_le_one ha0 ha1 (Nat.div_le_self k 2)
  have h2k : (2:ℝ) ≤ 2 ^ k := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hak : 0 ≤ a ^ (k / 2) := pow_nonneg ha0 _
  have hsum : ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j) ≤
      2 ^ k * a ^ (k / 2) := by
    calc ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k - j)
        ≤ ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * a ^ (k / 2) := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one ha0 ha1 (by omega)
      _ = (∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ)) * a ^ (k / 2) := by
          rw [Finset.sum_mul]
      _ ≤ 2 ^ k * a ^ (k / 2) := by
          apply mul_le_mul_of_nonneg_right _ hak
          calc (∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ))
              ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
                  simp only [Finset.mem_range]; omega
                · intros; positivity
            _ = 2 ^ k := by
                rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have hch : (k.choose (k / 2) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k (k / 2)
  split_ifs with h1 h2
  · nlinarith
  · nlinarith
  · nlinarith

/-- At `a = s/k` the gap is at most `6 · 2^{-⌊k/2⌋}` once `k ≥ 8s`. -/
private lemma gap_small' (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 2 ≤ k) (hks : 8 * s ≤ k) :
    pPoly k (s / k) - rPoly k (s / k) ≤ 6 * (1 / 2) ^ (k / 2) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have ha0 : 0 ≤ s / k := div_nonneg hs.le hkpos.le
  have ha1 : s / k ≤ 1 := div_le_one_of_le₀ (by linarith) hkpos.le
  refine (gap_le' k hk (s / k) ha0 ha1).trans ?_
  have h2k : (2:ℝ) ^ k ≤ 2 * 4 ^ (k / 2) := by
    have hk2 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hm : k % 2 ≤ 1 := by omega
    calc (2:ℝ) ^ k = 2 ^ (2 * (k / 2) + k % 2) := by rw [hk2]
      _ = 4 ^ (k / 2) * 2 ^ (k % 2) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 4 ^ (k / 2) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (2:ℝ) ^ (k % 2) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hm
            _ = 2 := by norm_num
      _ = 2 * 4 ^ (k / 2) := by ring
  have h4 : 4 * (s / k) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hkpos]; linarith
  have h4' : (4:ℝ) ^ (k / 2) * (s / k) ^ (k / 2) ≤ (1 / 2) ^ (k / 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 _
  have hak : 0 ≤ (s / k) ^ (k / 2) := pow_nonneg ha0 _
  calc 3 * 2 ^ k * (s / k) ^ (k / 2) ≤ 3 * (2 * 4 ^ (k / 2)) * (s / k) ^ (k / 2) := by gcongr
    _ = 6 * ((4:ℝ) ^ (k / 2) * (s / k) ^ (k / 2)) := by ring
    _ ≤ 6 * (1 / 2) ^ (k / 2) := by gcongr

private lemma tendsto_six_half' :
    Tendsto (fun k : ℕ => (6:ℝ) * (1 / 2) ^ (k / 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (Nat.tendsto_div_const_atTop (by norm_num : (2:ℕ) ≠ 0))
  have h6 := h.const_mul 6
  rw [mul_zero] at h6
  exact h6

/-- `r_k(s/k) → 1 + e^{-s} − e^{s}`. -/
private lemma tendsto_rPoly' (s : ℝ) :
    Tendsto (fun k : ℕ => rPoly k (s / k)) atTop (𝓝 (1 + Real.exp (-s) - Real.exp s)) := by
  have h1 := Real.tendsto_one_add_div_pow_exp s
  have h2 := Real.tendsto_one_add_div_pow_exp (-s)
  have : (fun k : ℕ => rPoly k (s / k)) =
      fun k : ℕ => 1 + (1 + (-s) / k) ^ k - (1 + s / k) ^ k := by
    funext k; unfold rPoly; rw [neg_div, ← sub_eq_add_neg]
  rw [this]
  exact (tendsto_const_nhds.add h2).sub h1

private lemma f_eq' (s : ℝ) : 1 + Real.exp (-s) - Real.exp s = 1 - 2 * Real.sinh s := by
  rw [Real.sinh_eq]; ring

/-- **Corollary 9.4.** `k γ_k → arsinh(1/2)` as `k → ∞`, and `arsinh(1/2) = log((1 + √5)/2)`. -/
theorem solution :
    Tendsto (fun k : ℕ => (k : ℝ) * gamma k) atTop (𝓝 (Real.arsinh (1 / 2))) ∧
      Real.arsinh (1 / 2) = Real.log ((1 + Real.sqrt 5) / 2) := by
  constructor
  · set t0 := Real.arsinh (1 / 2) with ht0
    have ht0pos : 0 < t0 := Real.arsinh_pos_iff.2 (by norm_num)
    have hsinh : Real.sinh t0 = 1 / 2 := Real.sinh_arsinh _
    have heta := WernerNondistill.eta_asymptotics
    rw [tendsto_order] at heta ⊢
    constructor
    · intro a ha
      filter_upwards [heta.1 a ha, eventually_ge_atTop 2] with k hk1 hk2
      have hlt := (eq_87 k hk2).2.2
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk2
      have hkpos : (0:ℝ) < k := by linarith
      have := mul_lt_mul_of_pos_left hlt hkpos
      linarith
    · intro b hb
      set s := (t0 + b) / 2 with hs
      have hs0 : 0 < s := by linarith
      have hst : t0 < s := by linarith
      have hsb : s < b := by linarith
      set F := 1 + Real.exp (-s) - Real.exp s with hF
      have hfs : F < 0 := by
        rw [hF, f_eq']
        have := Real.sinh_strictMono hst
        linarith
      have hev1 := (tendsto_rPoly' s).eventually (gt_mem_nhds (show F < F / 2 by linarith))
      have hev2 := tendsto_six_half'.eventually (gt_mem_nhds (show (0:ℝ) < -F / 2 by linarith))
      have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 * s)
      filter_upwards [hev1, hev2, hk, eventually_ge_atTop 2] with k hk1 hk2 hk3 hk4
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk4
      have hkpos : (0:ℝ) < k := by linarith
      have hD := gap_small' s hs0 k hk4 hk3
      have hp : pPoly k (s / k) < 0 := by linarith
      have hb1 : s / k ≤ 1 / 2 := by
        rw [div_le_iff₀ hkpos]; linarith
      have hg := gamma_lt' k hk4 (s / k) (div_pos hs0 hkpos) hb1 hp
      rw [lt_div_iff₀ hkpos] at hg
      linarith
  · rw [Real.arsinh]
    congr 1
    have h : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
      rw [show (1:ℝ) + (1 / 2) ^ 2 = (Real.sqrt 5 / 2) ^ 2 by
        rw [div_pow (Real.sqrt 5) (2:ℝ) 2, Real.sq_sqrt (by norm_num)]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [h]; ring
