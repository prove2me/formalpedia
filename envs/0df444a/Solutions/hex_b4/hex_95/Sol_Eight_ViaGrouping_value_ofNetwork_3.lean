-- Prove2me | solution 3 for Eight.ViaGrouping.value_ofNetwork
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:11.242699+00:00
-- url     : https://prove2.me/submissions/6d06ddc7-e81f-4ea1-bf30-af1ea0971472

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofNetwork; try unfold value; try unfold N.value; first | rfl | omega | ring | norm_num | simp_all | grind)
