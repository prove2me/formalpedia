-- Prove2me | solution 1 for OptTwoSrcExt.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:41:08.982865+00:00
-- url     : https://prove2.me/submissions/96c6f7da-5311-49d8-89e5-0fc938ddf888

import Mathlib

set_option autoImplicit false

theorem solution (ε ζ η γ ζR k : ℝ) (d p : ℕ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hζ : ζ ≤ ε ^ 4 / 2 ^ 20) (hη : η ≤ ε ^ 2 / 4096)
    (hγ : γ ≤ ε ^ 2 / (512 * ((2 : ℝ) ^ d) ^ 2))
    (hDMK : (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k ≤ ε ^ 2 / 64) :
    (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
        1 / 2 * Real.sqrt (ε ^ 2 / 64 + 2 * (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
          2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ + (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k) ≤
      ε / 4 ∧
    (ζR ≤ ε ^ 4 / 2 ^ 20 →
      (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
          1 / 2 * Real.sqrt (ε ^ 2 / 64 + 2 * (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
            2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ + (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k) +
          ζR < ε) ∧
    16 * (2 : ℝ) ^ p ≤ (2 : ℝ) ^ k := by
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have hε2p : 0 < ε ^ 2 := by positivity
  have hθ : 0 < ε ^ 2 / 64 := by positivity
  have hD : (0 : ℝ) < ((2 : ℝ) ^ d) ^ 2 := by positivity
  have hD1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hK : (0 : ℝ) < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hP : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  -- β bound
  have hA : 3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) ≤ ε ^ 2 / 4096 := by
    have h1 : 3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) ≤
        3 * (1 + ε ^ 2 / 64) * (ε ^ 4 / 2 ^ 20) / (ε ^ 2 / 64) := by gcongr
    have h2 : 3 * (1 + ε ^ 2 / 64) * (ε ^ 4 / 2 ^ 20) / (ε ^ 2 / 64) =
        3 * (1 + ε ^ 2 / 64) * ε ^ 2 / 16384 := by
      field_simp; ring
    rw [h2] at h1
    nlinarith
  have hβ : 3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η ≤ 3 * ε ^ 2 / 4096 := by linarith
  have hG : 2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ ≤ ε ^ 2 / 128 := by
    have h1 : 2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ ≤
        2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * (ε ^ 2 / (512 * ((2 : ℝ) ^ d) ^ 2)) := by gcongr
    have h2 : 2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * (ε ^ 2 / (512 * ((2 : ℝ) ^ d) ^ 2)) =
        2 * (1 + ε ^ 2 / 64) * ε ^ 2 / 512 := by
      field_simp
    rw [h2] at h1
    nlinarith
  have hS : Real.sqrt (ε ^ 2 / 64 + 2 * (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
          2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ + (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k) ≤
      ε / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have c1 : (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
        1 / 2 * Real.sqrt (ε ^ 2 / 64 + 2 * (3 * (1 + ε ^ 2 / 64) * ζ / (ε ^ 2 / 64) + 2 * η) +
          2 * (1 + ε ^ 2 / 64) * ((2 : ℝ) ^ d) ^ 2 * γ + (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k) ≤
      ε / 4 := by nlinarith
  refine ⟨c1, ?_, ?_⟩
  · intro hR
    have : ε ^ 4 / 2 ^ 20 < ε / 2 := by
      have : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      nlinarith
    linarith
  · have h1 : (2 : ℝ) ^ p / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p / (2 : ℝ) ^ k := by
      rw [mul_div_assoc]
      have : 0 ≤ (2 : ℝ) ^ p / (2 : ℝ) ^ k := by positivity
      nlinarith
    have h2 : (2 : ℝ) ^ p / (2 : ℝ) ^ k ≤ 1 / 1024 := by linarith
    rw [div_le_iff₀ hK] at h2
    linarith
