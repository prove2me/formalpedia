-- Prove2me | solution 2 for CircuitLowerBound.Tab.bool_copy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:29.002862+00:00
-- url     : https://prove2.me/submissions/f69eeea4-d60b-40f8-8420-3494753eefbb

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
theorem solution {x y z : Bool} : ((x = false ∨ y = false ∨ z = true) ∧ (x = false ∨ y = true ∨ z = false)) ↔ (x = true → y = z) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold false; try unfold true; first | tauto | simp_all | grind | aesop)
