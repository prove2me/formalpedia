-- Prove2me | solution 1 for PlatformEntry.Protective.proposition1_entry_threshold
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:28.975986+00:00
-- url     : https://prove2.me/submissions/0f1e5c73-4d8f-42cc-aeca-9dc959856146

import Mathlib
import Definitions.hex_3a.hex_75.Def_PlatformEntry_Protective_Model

open PlatformEntry.Regimes PlatformEntry.Protective

private theorem coefficient_signs (δ f β : ℝ) (hbox : InBox δ f β) (h5 : cond5 δ f β) :
    0 < D δ f β ∧ 0 < -EN δ f β := by
  obtain ⟨hd, hd1, hf, hf1, hb, hb1⟩ := hbox
  have hd' := sub_nonneg.mpr hd1
  have hf' := sub_pos.mpr hf1
  have hb' := sub_nonneg.mpr hb1
  have hb2 : β ^ 2 ≤ 1 := by
    simpa only [pow_two, one_mul] using mul_le_mul hb1 hb1 hb zero_le_one
  have hb2' := sub_nonneg.mpr hb2
  have ht : 0 < 2 - β * (1 + f) := by
    rw [show 2 - β * (1 + f) = (1 - β) * (1 + f) + (1 - f) by ring]
    positivity
  constructor
  · change 0 < N5 δ f β at h5
    have hc : 0 < 4 - β ^ 2 * (2 + f) := by
      linarith only [hf1, mul_le_mul_of_nonneg_right hb2 (show 0 ≤ 2 + f by positivity)]
    have hm : 0 < 4 - β - β ^ 2 * (1 + f) := by
      linarith only [hb1, hf1, mul_le_mul_of_nonneg_right hb2 (show 0 ≤ 1 + f by positivity)]
    have he : 0 < 8 - 2 * β ^ 2 := by linarith only [hb2]
    let R := β * (1 + f) * N5 δ f β + (4 - β ^ 2 * (2 + f)) * (2 - β * (1 + f))
    let S := (8 - 2 * β ^ 2) * (1 - f) + 8 * β * (1 + f) * (1 - β) +
      β ^ 2 * f ^ 2 + β ^ 2 * (β * (1 + f) - f) ^ 2
    let M := 3 * β ^ 2 * (1 - f) + 8 * (1 - β ^ 2) +
      β * (1 + f) * (1 - β) * (4 - β - β ^ 2 * (1 + f)) + 2 * δ * β ^ 2 * (1 + f)
    have hR : 0 < R := by unfold R; positivity
    have hS : 0 < S := by unfold S; positivity
    have hM : 0 ≤ M := by unfold M; positivity
    have hD : D δ f β = (1 - δ) * R + δ ^ 2 * S + δ * (1 - δ) * M := by
      unfold R S M D N5
      ring
    rw [hD]
    rcases hd1.lt_or_eq with hlt | heq
    · have : 0 < 1 - δ := sub_pos.mpr hlt
      positivity
    · rw [heq]
      simpa using hS
  · have hc : 0 < 4 - β ^ 2 * f := by
      linarith only [hf1, mul_le_mul_of_nonneg_right hb2 hf]
    have hE : -EN δ f β = (4 - β ^ 2 * f) * (2 - β * (1 + f)) ^ 2 +
        2 * δ * f * ((4 - β ^ 2 * f) * ((1 - β) * (1 + f) + (1 - δ) * (1 - f)) +
          δ * β ^ 2) := by
      unfold EN
      ring
    rw [hE]
    positivity

theorem solution (δ f β K : ℝ) (hbox : PlatformEntry.Regimes.InBox δ f β) (h5 : PlatformEntry.Regimes.cond5 δ f β)
    (hK : 0 < K) :
    0 < Delta δ f β K ∧
      ∀ A : ℝ, 0 ≤ A → (0 < entryGain δ f β K A ↔ Delta δ f β K < A) := by
  obtain ⟨hD, hE⟩ := coefficient_signs δ f β hbox h5
  have hden : 0 < 4 * D δ f β := by positivity
  have hrad : 0 < K * (4 * D δ f β) / (-EN δ f β) := div_pos (mul_pos hK hden) hE
  have hΔ : Delta δ f β K = Real.sqrt (K * (4 * D δ f β) / (-EN δ f β)) := by
    unfold Delta
    rw [div_neg_eq_neg_div, neg_div]
  rw [hΔ]
  refine ⟨Real.sqrt_pos.2 hrad, ?_⟩
  intro A hA
  unfold entryGain
  rw [Real.sqrt_lt hrad.le hA, div_lt_iff₀ hE, sub_pos, lt_div_iff₀ hden, mul_neg]
