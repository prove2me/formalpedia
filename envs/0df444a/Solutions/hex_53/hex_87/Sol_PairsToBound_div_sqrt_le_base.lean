-- Prove2me | solution 1 for PairsToBound.div_sqrt_le_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:39:50.109198+00:00
-- url     : https://prove2.me/submissions/33733e96-047b-484b-ba85-c3e6c4227522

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
import Theorems.hex_01.hex_00.Thm_VariableBound_Paper_lg_add_four


set_option autoImplicit false
section
section
open PairsToBound
open MainTheoremForms VariableBound.Paper
namespace PairsToBound
theorem _root_.solution {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) / Real.sqrt (lg n) ≤ n * lg (lg n) / Real.sqrt (lg n) := by
  obtain ⟨-, -, hl1, -, -⟩ := lg_add_four hn
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg n) hl1) (Real.sqrt_nonneg _)
end PairsToBound
