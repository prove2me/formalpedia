-- Prove2me | solution 1 for KhintchineTwoRegime.sixProfile_mem_Cn
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T16:10:48.335829+00:00
-- url     : https://prove2.me/submissions/7ee91106-f712-4c12-80d4-966c697cfda3

import Mathlib
import Definitions.hex_ad.hex_b0.Def_KhintchineTwoRegime_Cn
import Definitions.hex_2b.hex_10.Def_KhintchineTwoRegime_sixProfile

open KhintchineTwoRegime HighDimProb.SparseRecovery

theorem sixProfileMemCn_sum_six (n : ℕ) (hn : 6 ≤ n) (g : ℕ → ℝ)
    (hg : ∀ k, 6 ≤ k → g k = 0) :
    ∑ i : Fin n, g i.val = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_eq_sum_range g n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add, Finset.sum_eq_zero (f := fun x => g (6 + x)) (fun x _ => hg _ (by omega))]
  simp [Finset.sum_range_succ]

theorem solution (n : ℕ) (hn : 6 ≤ n) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (Real.sqrt (2 - Real.sqrt 2)) (Real.sqrt (2 - Real.sqrt 966 / 22))) :
    sixProfile n τ ∈ Cn n τ := by
  obtain ⟨h1, h2⟩ := hτ
  have hτ0 : 0 ≤ τ := le_trans (Real.sqrt_nonneg _) h1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hs2lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h966 : 31 < Real.sqrt 966 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h966' : Real.sqrt 966 < 32 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht1 : 2 - Real.sqrt 2 ≤ τ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have ht2 : τ ^ 2 ≤ 2 - Real.sqrt 966 / 22 := by
    have := pow_le_pow_left₀ hτ0 h2 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hd0 : 0 ≤ 2 - τ ^ 2 := by linarith
  have hd1 : 2 - τ ^ 2 ≤ Real.sqrt 2 := by linarith
  have hdsq : (2 - τ ^ 2) ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ hd0 hd1 2; linarith
  have hrad : 0 ≤ τ ^ 2 - τ ^ 4 / 4 - 1 / 2 := by nlinarith
  have hsq : Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) ^ 2 = τ ^ 2 - τ ^ 4 / 4 - 1 / 2 :=
    Real.sq_sqrt hrad
  have hs0 : 0 ≤ Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) := Real.sqrt_nonneg _
  have hr0 : 0 ≤ (2 - τ ^ 2) / (2 * Real.sqrt 2) := by positivity
  have hr2 : ((2 - τ ^ 2) / (2 * Real.sqrt 2)) ^ 2 = (2 - τ ^ 2) ^ 2 / 8 := by
    rw [div_pow, mul_pow, hs2]; norm_num
  have hrs : Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) ≤ (2 - τ ^ 2) / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hr0, ?_⟩
    rw [hr2]; nlinarith
  have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, hs2]; norm_num
  have hcross : (2 - τ ^ 2) / (2 * Real.sqrt 2) * (1 / Real.sqrt 2) = (2 - τ ^ 2) / 4 := by
    field_simp; rw [hs2]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    simp only [sixProfile]
    split_ifs <;> first | omega | linarith | exact le_refl _
  · intro i
    simp only [sixProfile]
    split_ifs <;> first | positivity | exact le_refl _
  · unfold l2Norm
    have e := sixProfileMemCn_sum_six n hn
      (fun k => (if k < 4 then (2 - τ ^ 2) / (2 * Real.sqrt 2)
        else if k < 6 then Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) else 0) ^ 2)
      (by intro k hk; rw [if_neg (by omega), if_neg (by omega)]; ring)
    try simp only at e
    simp only [sixProfile]
    rw [e]
    norm_num
    rw [hr2, hsq]; ring
  · unfold l2Norm
    have e := sixProfileMemCn_sum_six n hn
      (fun k => ((if k < 4 then (2 - τ ^ 2) / (2 * Real.sqrt 2)
        else if k < 6 then Real.sqrt (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) else 0)
        - (if k < 2 then 1 / Real.sqrt 2 else 0)) ^ 2)
      (by intro k hk; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring)
    try simp only at e
    simp only [Pi.sub_apply, sixProfile, omegaStar]
    rw [e]
    norm_num
    have hd : ((2 - τ ^ 2) / (2 * Real.sqrt 2) - (Real.sqrt 2)⁻¹) ^ 2 = τ ^ 4 / 8 := by
      have h' : (2 - τ ^ 2) / (2 * Real.sqrt 2) - (Real.sqrt 2)⁻¹
          = -τ ^ 2 / (2 * Real.sqrt 2) := by
        field_simp; ring
      rw [h', div_pow, mul_pow, hs2]; ring
    rw [hd, hr2, hsq]
    rw [show τ ^ 4 / 8 + τ ^ 4 / 8 + (2 - τ ^ 2) ^ 2 / 8 + (2 - τ ^ 2) ^ 2 / 8
        + (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) + (τ ^ 2 - τ ^ 4 / 4 - 1 / 2) = τ ^ 2 by ring]
    exact Real.sqrt_sq hτ0
