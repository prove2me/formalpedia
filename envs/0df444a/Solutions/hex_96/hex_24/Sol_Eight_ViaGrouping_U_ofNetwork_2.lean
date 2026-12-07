-- Prove2me | solution 2 for Eight.ViaGrouping.U_ofNetwork
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:04.845711+00:00
-- url     : https://prove2.me/submissions/5f8b3c7e-e4ae-4c4e-be3c-4b14dac8597d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_c3.Def_Eight_ViaGrouping_Defs
import Mathlib.Tactic
import Definitions.hex_ef.hex_06.Def_Eight_ViaGrouping_Bridge
set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Finset Stepped Eight.SecNetworks
variable {g : ℕ}
theorem solution (N : Paper.Network (Fin g) (List Bool) (List Bool)) (n : Fin g → ℕ) : (ofNetwork N n).U = N.U := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
