-- Prove2me | solution 1 for P2M_CircuitLowerBound_Tab_getElem__input_355f6a66df35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:14:59.240714+00:00
-- url     : https://prove2.me/submissions/6aa46c61-5ed9-4dd9-af35-8123b200d7c1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Mathlib.Tactic
import Definitions.hex_da.hex_fd.Def_CircuitLowerBound_Tab_Complete
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool) [Finite (Case N)]
variable {N}
omit [Finite (Case N)]
namespace CircuitLowerBound.Tab
theorem _root_.solution (P : ℕ) (y : List Bool) {q : ℕ} (hq : q < P) :
    ((unary P ++ y).map N.inputAlphabet.invFun)[q]? = some (N.inputAlphabet.symm true) := by
  simp [unary, List.getElem?_append_left, hq]
end CircuitLowerBound.Tab
