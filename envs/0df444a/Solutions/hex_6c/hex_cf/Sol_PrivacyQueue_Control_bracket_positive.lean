-- Prove2me | solution 1 for PrivacyQueue.Control.bracket_positive
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:36.09306+00:00
-- url     : https://prove2.me/submissions/5f408df0-0f59-4ced-80f9-7970e3b22e12

import Mathlib
import Definitions.hex_c8.hex_02.Def_PrivacyQueue_Control_Model

open PrivacyQueue.Control

private lemma chord_pos {x y γ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : γ ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - γ) * x + γ * y := by
  rcases hg.1.eq_or_lt with h | h
  · subst γ
    simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hg.2) hx.le) (mul_pos h hy)

theorem solution (P : Params) (hS : P.Standing)
    (hCritical : P.α * (1 + P.σ) ≠ 1) :
    (P.mu - P.α * P.lam) * (P.α ^ 2 * P.σ ^ 2 + (P.α - 1) ^ 2) -
        P.α * (1 - P.α) * Gam P 0 =
      P.mu * (1 - P.α * (1 + P.σ)) ^ 2 *
        (P.σ * P.mu - (1 - P.α) * P.lam - P.σ * P.α * P.lam) /
        (P.σ * P.mu - (1 - P.α) * P.lam) ∧
    (P.mu - P.α * P.lam) * (P.α ^ 2 * P.σ ^ 2 + (P.α - 1) ^ 2) -
        P.α * (1 - P.α) * Gam P 1 =
      (P.mu - P.α * P.lam) * (1 - P.α * (1 + P.σ)) ^ 2 ∧
    ∀ γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 →
      0 < (P.mu - P.α * P.lam) *
        (P.α ^ 2 * P.σ ^ 2 + (P.α - 1) ^ 2) -
        P.α * (1 - P.α) * Gam P γ := by
  rcases hS with ⟨hμ, hσ, _, ha, ha', hlam, hload, _, _⟩
  let m := P.mu - P.α * P.lam
  let B := P.σ * P.mu - (1 - P.α) * P.lam
  let S := B - P.σ * P.α * P.lam
  let t := 1 - P.α * (1 + P.σ)
  let D := fun γ : ℝ => (1 - γ) * B + γ * (P.σ * m)
  let E := fun γ : ℝ => m * (P.α ^ 2 * P.σ ^ 2 + (P.α - 1) ^ 2) -
    P.α * (1 - P.α) * Gam P γ
  have ha₁ : 0 ≤ 1 - P.α := sub_nonneg.mpr ha'
  have hden : 0 < 1 + P.α * (P.σ - 1) := by
    linarith only [chord_pos zero_lt_one hσ (γ := P.α) ⟨ha, ha'⟩]
  unfold Params.mubar at hload
  have hSpos : 0 < S := by
    dsimp [S, B]
    linarith only [(lt_div_iff₀ hden).mp hload]
  have hB : 0 < B := by
    unfold S at hSpos
    exact lt_of_le_of_lt (mul_nonneg (mul_nonneg hσ.le ha) hlam.le) (sub_pos.mp hSpos)
  have hC : 0 < P.σ * m := by
    dsimp [S, B] at hSpos
    dsimp [m]
    linarith only [hSpos, mul_nonneg ha₁ hlam.le]
  have hm : 0 < m := pos_of_mul_pos_right hC hσ.le
  have hD (γ : ℝ) (hg : γ ∈ Set.Icc (0 : ℝ) 1) : 0 < D γ := chord_pos hB hC hg
  have hmain (γ : ℝ) (hg : γ ∈ Set.Icc (0 : ℝ) 1) :
      E γ * D γ = t ^ 2 * ((1 - γ) * (P.mu * S) + γ * (m * (P.σ * m)) +
        γ * (1 - γ) * (P.α * (1 - P.α)) * P.lam ^ 2) := by
    have hΓ : Gam P γ = D γ + (P.σ * m) ^ 2 / D γ := by
      rw [Gam, show D γ = γ * P.lam * (1 - P.α * (1 + P.σ)) + B by
        dsimp [D, m, B]; ring, mul_pow,
        show 1 - P.α - P.α * P.σ = 1 - P.α * (1 + P.σ) by ring]
    calc
      E γ * D γ = m * t ^ 2 * D γ - P.α * (1 - P.α) * (D γ - P.σ * m) ^ 2 := by
        unfold E
        rw [hΓ, sub_mul, mul_assoc (P.α * (1 - P.α)), add_mul, div_mul_cancel₀ _ (hD γ hg).ne']
        unfold t
        ring
      _ = _ := by
        rw [show D γ - P.σ * m = -(1 - γ) * P.lam * t by
          dsimp [D, B, m, t]; ring,
          show P.mu * S = m * B - P.α * (1 - P.α) * P.lam ^ 2 by
            dsimp [S, B, m]; ring]
        unfold D
        ring
  refine ⟨?_, ?_, ?_⟩
  · change E 0 = P.mu * t ^ 2 * S / B
    apply (eq_div_iff hB.ne').mpr
    have h := hmain 0 (Set.left_mem_Icc.mpr zero_le_one)
    simp [D] at h
    rw [h]
    ring
  · change E 1 = m * t ^ 2
    apply mul_right_cancel₀ hC.ne'
    have h := hmain 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp [D] at h
    rw [h]
    ring
  · intro γ hg
    change 0 < E γ
    apply pos_of_mul_pos_left _ (hD γ hg).le
    rw [hmain γ hg]
    apply mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hCritical.symm))
    apply add_pos_of_pos_of_nonneg (chord_pos (mul_pos hμ hSpos) (mul_pos hm hC) hg)
    exact mul_nonneg (mul_nonneg (mul_nonneg hg.1 (sub_nonneg.mpr hg.2))
      (mul_nonneg ha ha₁)) (sq_nonneg _)
