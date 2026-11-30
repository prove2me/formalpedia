-- Prove2me | solution 2 for VariableBound.StepParity.ev_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:45:03.680502+00:00
-- url     : https://prove2.me/submissions/c43be26a-2858-4c4f-93a7-3b256afae1c6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8e.hex_43.Def_AppVariablesStatement
import Definitions.hex_a3.hex_0f.Def_ClauseBound_ParityChecks_StepOne
import Definitions.hex_a3.hex_0f.Def_ClauseBound_ParityChecks_StepOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Definitions.hex_dd.hex_d7.Def_VariableBound_StepParity

set_option autoImplicit false
section
section
open VariableBound VariableBound.StepParity
open Finset ParityChecks AppVariables
variable {X E : Type} [DecidableEq E]
namespace VariableBound.StepParity
theorem _root_.solution (q : ℕ) : ev q ≤ 1 := by
  unfold ev; split_ifs <;> norm_num
end VariableBound.StepParity
