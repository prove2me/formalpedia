-- Prove2me | solution 2 for Eight.ViaGrouping.value_ofNetwork
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:37.865894+00:00
-- url     : https://prove2.me/submissions/5b33e042-a286-4e0f-9619-74860ead07c3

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
theorem solution (N : Paper.Network (Fin g) (List Bool) (List Bool)) (n : Fin g → ℕ) : (ofNetwork N n).value = N.value := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
