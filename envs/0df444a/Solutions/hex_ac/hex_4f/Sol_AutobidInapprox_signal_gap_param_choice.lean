-- Prove2me | solution 1 for AutobidInapprox.signal_gap_param_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:27:47.206013+00:00
-- url     : https://prove2.me/submissions/41cbc573-4740-4e12-870d-7c4f9a0bb5d6

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem solution (γ ε' : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε' : 0 < ε') :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧
      3 * δ + γ * (1 - δ) ≤ γ + ε' ∧
      2 * (3 * δ + γ + (1 + ε)) ≤ (2 - ε) * (1 + γ + ε') := by
  set t := ε' / (10 + ε') with ht
  have hpos : 0 < 10 + ε' := by linarith
  have ht0 : 0 < t := div_pos hε' hpos
  have htt : t * (10 + ε') = ε' := by rw [ht]; field_simp
  have ht1 : t < 1 := by nlinarith
  refine ⟨t, t, ht0, ht1, ht0, ?_, ?_⟩
  · nlinarith
  · -- (2 - t)(1+γ+ε') - 2(1 + γ + 4t) = 2ε' - t(9 + γ + ε') ≥ 2ε' - t(10+ε') = ε' > 0
    nlinarith [mul_nonneg ht0.le (show (0:ℝ) ≤ 1 - γ by linarith)]
