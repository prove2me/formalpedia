-- Prove2me | solution 2 for Eight.SecNetworks.copyAt_eq_block
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:35.924498+00:00
-- url     : https://prove2.me/submissions/df15b352-b05b-462b-ae62-c925f6f61351

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c9.hex_6b.Def_Eight_SecNetworks_Defs
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Mathlib.Tactic
import Definitions.hex_cd.hex_ab.Def_Eight_SecNetworks_Clique
set_option autoImplicit false
section
section
open Eight Eight.SecNetworks
open Groundwork Groundwork.Prog Finset
theorem solution (lam w w' : ℕ) (z : List Bool) : copyAt lam w w' z = block lam (place w w') z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
