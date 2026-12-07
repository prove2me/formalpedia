-- Prove2me | solution 2 for WidthK.ProgMain.toFin_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:44.47709+00:00
-- url     : https://prove2.me/submissions/75d728cb-446f-4d2b-a11e-1745502d9cf1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Mathlib.Tactic.Linarith
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
set_option autoImplicit false
section
section
open WidthK WidthK.ProgMain
open Finset Groundwork Groundwork.Sparsify WidthK.Prog
variable {θ : ℕ → ℕ} {k D T q leafB : ℕ} {Ok : Finset (Finset PLit) → Prop}
  {Node : Finset (Finset PLit) → Finset (Finset PLit) → ℕ → ℕ → Prop}
theorem solution (H : PCl) : toFin [H] = {H.toFinset} := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
