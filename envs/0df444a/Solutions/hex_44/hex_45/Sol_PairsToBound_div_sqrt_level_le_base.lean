-- Prove2me | solution 1 for PairsToBound.div_sqrt_level_le_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T01:29:38.011039+00:00
-- url     : https://prove2.me/submissions/f23bc253-9ebd-476b-aa4f-33e1194e726d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_79.hex_3f.Def_VariableBound_Printed_VariablesA_StepSparsify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
import Theorems.hex_53.hex_87.Thm_PairsToBound_div_sqrt_le_base
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_01.hex_00.Thm_VariableBound_Paper_lg_add_four
import Theorems.hex_db.hex_01.Thm_VariableBound_Paper_lg_mono


set_option autoImplicit false
section
section
open PairsToBound
open MainTheoremForms VariableBound.Paper
namespace PairsToBound
theorem _root_.solution {K₀ n : ℕ} (hn : 4 ≤ n) (h : n < K₀ ^ 17) : (n : ℝ) / Real.sqrt (17 * lg K₀) ≤ n * lg (lg n) / Real.sqrt (lg n) := by
  obtain ⟨hL2, -, -, -, -⟩ := lg_add_four hn
  have hs : 0 < Real.sqrt (lg n) := Real.sqrt_pos.2 (by linarith)
  have hle : lg n ≤ 17 * lg K₀ := by
    have h1 : lg n ≤ lg ((K₀ : ℝ) ^ 17) := lg_mono (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h.le)
    have h2 : lg ((K₀ : ℝ) ^ 17) = 17 * lg K₀ := by
      unfold lg
      rw [Real.logb_pow]
      norm_num
    linarith
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hs (Real.sqrt_le_sqrt hle)).trans (div_sqrt_le_base hn)
end PairsToBound
