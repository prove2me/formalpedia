-- Prove2me | solution 1 for MFInterchange.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:51:56.29019+00:00
-- url     : https://prove2.me/submissions/5577835b-1b74-43b9-a2c9-6e784fa93532

import Theorems.hex_a0.hex_88.Thm_MFInterchange_proposition_3_1
import Theorems.hex_fe.hex_87.Thm_MFInterchange_theorem_3_2
import Theorems.hex_cc.hex_81.Thm_MFInterchange_theorem_3_8

open MFInterchange Matrix

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (β < βmin d → ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((K * (n : ℝ) ^ (-c₁) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n)) ∧
    (βmin d < β → β < d → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n) ∧
      DaviesMFHeis.gap (Lloc G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal)) ∧
    ((d : ℝ) < β → ∃ c₂ K : ℝ, 0 < c₂ ∧ 0 < K ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((K * (n : ℝ) ^ (-c₂) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨a, b, ha, hb, bounds⟩ := theorem_3_2 d hd2
  let B := a * Real.exp (b * β)
  have hB : 0 < B := mul_pos ha (Real.exp_pos _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge B
  have sectors (n : ℕ) (G : GellMann d) (hn : 2 ≤ n) (hN : N₀ ≤ n) :
      min (DaviesMFHeis.gapOn (Lloc G β n) (Ad d n)) (((1 / (n : ℝ)) : ℝ) : EReal) ≤
        DaviesMFHeis.gap (Lloc G β n) := by
    rw [(proposition_3_1 d n hd2 hn G β hβ).2.2.2]
    apply le_min (min_le_left ..)
    apply (min_le_right ..).trans
    have hh := bounds G β hβ n hn
    refine le_min hh.1.2 (le_trans ?_ hh.2.2)
    exact EReal.coe_le_coe_iff.mpr (one_div_le_one_div_of_le hB (hN₀.trans (by exact_mod_cast hN)))
  have radial (n : ℕ) (G : GellMann d) (hn : 2 ≤ n) :
      DaviesMFHeis.gap (Lloc G β n) ≤ DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) := by
    rw [(proposition_3_1 d n hd2 hn G β hβ).2.2.2]
    exact min_le_left .. 
  obtain ⟨away, inside⟩ := theorem_3_8 d hd
  have poly (hreg : β < βmin d ∨ (d : ℝ) < β) :
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((K * (n : ℝ) ^ (-c) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n) := by
    obtain ⟨C, N, h⟩ := away β hβ hreg
    refine ⟨max 1 C, 1, lt_of_lt_of_le zero_lt_one (le_max_left ..), zero_lt_one,
      max 2 (max N N₀), fun G n hn => ?_⟩
    have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨he, hr⟩ := h G n (by omega)
    rw [one_mul]
    apply le_trans _ (sectors n G (by omega) (by omega))
    apply le_min
    · rw [← he]
      exact (EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow_of_exponent_le h₁
        (neg_le_neg (le_max_right ..)))).trans hr
    · apply EReal.coe_le_coe_iff.mpr
      simpa only [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_one, one_div] using Real.rpow_le_rpow_of_exponent_le h₁ (neg_le_neg (le_max_left 1 C))
  refine ⟨fun h => poly (Or.inl h), ?_, fun h => poly (Or.inr h)⟩
  intro h₁ h₂
  obtain ⟨c, C, hc, hcC, N, h⟩ := inside β h₁ h₂
  refine ⟨c, max 1 C, hc, hcC.le.trans (le_max_right ..), max 2 (max N N₀),
    fun G n hn => ?_⟩
  obtain ⟨he, hl, hu⟩ := h G n (by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · apply le_trans _ (sectors n G (by omega) (by omega))
    apply le_min
    · rw [← he]
      exact (EReal.coe_le_coe_iff.mpr (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right ..) hn₀.le)))).trans hl
    · apply EReal.coe_le_coe_iff.mpr
      rw [Real.exp_neg, ← inv_eq_one_div]
      apply inv_anti₀ hn₀
      calc
        (n : ℝ) ≤ max 1 C * n := le_mul_of_one_le_left hn₀.le (le_max_left ..)
        _ ≤ _ := by linarith [Real.add_one_le_exp (max 1 C * n)]
  · exact (radial n G (by omega)).trans (he ▸ hu)
