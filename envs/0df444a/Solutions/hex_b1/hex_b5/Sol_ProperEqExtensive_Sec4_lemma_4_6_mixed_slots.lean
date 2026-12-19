-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_6_mixed_slots
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:31:22.462821+00:00
-- url     : https://prove2.me/submissions/72b8d703-8b74-4d1d-92f6-19daf63c139c

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_mixed_slots' (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hk : k ≤ N) (ε εh : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d)) (X Y a b : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X ≤ εh * Y) :
    (a ≤ 2 * X → a ≤ ε * (Y / (4 * (N : ℝ) ^ 2 * d) * ε ^ k)) ∧
      (Y / (4 * (N : ℝ) ^ 2 * d) ≤ b → X / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ ε * b) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := 4 * (N : ℝ) ^ 2 * d with hD
  have hDpos : 0 < D := by positivity
  have hD8 : (8 * (N : ℝ) ^ 2 * d) = 2 * D := by rw [hD]; ring
  rw [hD8] at hεh
  have hεN : ε ^ N ≤ ε ^ k := pow_le_pow_of_le_one hε0.le hε1 hk
  have hεN1 : ε ^ N ≤ 1 := pow_le_one₀ hε0.le hε1
  have hek1 : ε ^ k ≤ 1 := pow_le_one₀ hε0.le hε1
  have hek0 : 0 ≤ ε ^ k := (pow_pos hε0 k).le
  -- ε̂ · Y ≤ ε^{N+1} Y / (2D)
  have h1 : X ≤ ε ^ (N + 1) * Y / (2 * D) := by
    calc X ≤ εh * Y := hXY
      _ ≤ ε ^ (N + 1) / (2 * D) * Y := mul_le_mul_of_nonneg_right hεh hY
      _ = ε ^ (N + 1) * Y / (2 * D) := by ring
  constructor
  · intro ha
    have h2 : 2 * X ≤ ε * (ε ^ N * (Y / D)) := by
      have : 2 * (ε ^ (N + 1) * Y / (2 * D)) = ε * (ε ^ N * (Y / D)) := by
        field_simp; ring
      linarith
    have h3 : ε * (ε ^ N * (Y / D)) ≤ ε * (Y / D * ε ^ k) := by
      have hYD : 0 ≤ Y / D := div_nonneg hY hDpos.le
      have : ε ^ N * (Y / D) ≤ Y / D * ε ^ k := by nlinarith
      exact mul_le_mul_of_nonneg_left this hε0.le
    linarith
  · intro hb
    -- X ≤ ε Y (since ε̂ ≤ ε), so X/D · ε^k ≤ X/D ≤ ε Y / D ≤ ε b
    have hXe : X ≤ ε * Y := by
      have : ε ^ (N + 1) * Y / (2 * D) ≤ ε * Y := by
        rw [div_le_iff₀ (by positivity)]
        have : ε ^ (N + 1) = ε * ε ^ N := by ring
        rw [this]
        have hεY : 0 ≤ ε * Y := mul_nonneg hε0.le hY
        have h2D : ε ^ N ≤ 2 * D := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2D hεY]
      linarith
    calc X / D * ε ^ k ≤ X / D := by
          have : 0 ≤ X / D := div_nonneg hX hDpos.le
          nlinarith
      _ ≤ ε * Y / D := div_le_div_of_nonneg_right hXe hDpos.le
      _ = ε * (Y / D) := by ring
      _ ≤ ε * b := mul_le_mul_of_nonneg_left hb hε0.le

end ProperEqExtensive.Sec4

theorem solution (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hk : k ≤ N) (ε εh : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d)) (X Y a b : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X ≤ εh * Y) :
    (a ≤ 2 * X → a ≤ ε * (Y / (4 * (N : ℝ) ^ 2 * d) * ε ^ k)) ∧
      (Y / (4 * (N : ℝ) ^ 2 * d) ≤ b → X / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ ε * b) :=
  ProperEqExtensive.Sec4.lemma_4_6_mixed_slots' N d k hN hd hk ε εh hε0 hε1 hεh0 hεh X Y a b hX hY hXY
