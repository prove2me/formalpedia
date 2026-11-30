-- Prove2me | solution 1 for PermSymQuery.Quadratic.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:15:03.532139+00:00
-- url     : https://prove2.me/submissions/369de290-f460-4d7f-902d-d9c58e3d8e12

import Mathlib
import Definitions.hex_8f.hex_a5.Def_PermSymQuery_Quadratic_Model

set_option autoImplicit false
open PermSymQuery.Quadratic

theorem solution {N q : ℕ} (hq : 1 ≤ q) (hN : K * q ^ 2 < N) :
    q + 1 < K * q ^ 2 ∧ K * q ^ 2 < N ∧ 3 * q + 2 ≤ N ∧
      2 * (q : ℝ) * eta N (K * q ^ 2) q ≤ (1 : ℝ) / 8 := by
  have hK : K = 10 ^ 8 := rfl
  have hq2 : q ≤ q ^ 2 := by nlinarith
  refine ⟨by rw [hK]; nlinarith, hN, by rw [hK] at hN; nlinarith, ?_⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (10 ^ 8 : ℝ) * (q : ℝ) ^ 2 < N := by
    have : ((K * q ^ 2 : ℕ) : ℝ) < N := by exact_mod_cast hN
    rw [hK] at this; push_cast at this; linarith
  have hs : ((K * q ^ 2 : ℕ) : ℝ) = 10 ^ 8 * (q : ℝ) ^ 2 := by rw [hK]; push_cast; ring
  unfold eta
  rw [hs]
  set x : ℝ := (q : ℝ) with hxdef
  have hx2 : x ≤ x ^ 2 := by nlinarith
  -- term 1
  have h1 : 60 / Real.sqrt ((N : ℝ) - x) ≤ 60 / (5000 * x) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply Real.le_sqrt_of_sq_le
    nlinarith
  -- term 2
  have h2 : (x + 1) / ((N : ℝ) - 2 * x - 1) ≤ 2 / (10 ^ 7 * x) := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  -- term 3
  have h3 : Real.sqrt (2 / (10 ^ 8 * x ^ 2 - x - 1)) ≤ 1 / (1000 * x) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have hsum : 2 * x * (60 / (5000 * x) + 2 / (10 ^ 7 * x) + 2 * (1 / (1000 * x))) = 7 / 250 + 4 / 10 ^ 7 := by
    field_simp; ring
  have hx0 : 0 < x := by linarith
  calc 2 * x * (60 / Real.sqrt ((N : ℝ) - x) + (x + 1) / ((N : ℝ) - 2 * x - 1) +
        2 * Real.sqrt (2 / (10 ^ 8 * x ^ 2 - x - 1)))
      ≤ 2 * x * (60 / (5000 * x) + 2 / (10 ^ 7 * x) + 2 * (1 / (1000 * x))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ 1 / 8 := by rw [hsum]; norm_num
