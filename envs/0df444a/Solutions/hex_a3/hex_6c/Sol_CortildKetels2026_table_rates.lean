-- Prove2me | solution 1 for CortildKetels2026.table_rates
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:44:40.138898+00:00
-- url     : https://prove2.me/submissions/c4840068-bd64-4d7e-83ae-982f3765abeb

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem table_rates_arch (L μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ) (hγL : γ * L ≤ 1) :
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + γ * μ * (2 - γ * L)) ∧
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + 2 * γ * μ) ∧
    ((1 + γ * L) / (1 + γ * L + γ * μ)) ^ 2
      ≤ (1 + γ * L) ^ 2 / ((1 + γ * L) ^ 2 + γ * μ * (2 + γ * L)) := by
  have hgm : 0 < γ * μ := mul_pos hγ hμ
  have hgL : 0 < γ * L := mul_pos hγ hL
  refine ⟨?_, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  · apply one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (1 + γ * L) ^ 2 := by positivity
    nlinarith [mul_nonneg this (mul_nonneg hgm.le hgm.le)]

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution (L μ γ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ) (hγL : γ * L ≤ 1) :
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + γ * μ * (2 - γ * L)) ∧
    1 / (1 + γ * μ) ^ 2 ≤ 1 / (1 + 2 * γ * μ) ∧
    ((1 + γ * L) / (1 + γ * L + γ * μ)) ^ 2
      ≤ (1 + γ * L) ^ 2 / ((1 + γ * L) ^ 2 + γ * μ * (2 + γ * L)) := by
  apply CortildKetels2026.table_rates_arch <;> assumption
