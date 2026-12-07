-- Prove2me | solution 2 for CircuitLowerBound.Tab.or_self3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:25.307363+00:00
-- url     : https://prove2.me/submissions/a2b5cbd9-d739-4fdf-b086-a6222575a935

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Mathlib.Tactic
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool)
variable {N}
variable (N) [Finite (Case N)] [∀ k, Finite (N.tm.Γ k)]
variable {N}
theorem solution {p : Prop} : (p ∨ p ∨ p) ↔ p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
