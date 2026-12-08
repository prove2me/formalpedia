-- Prove2me | solution 3 for Eight.SecNetworks.copyAt_eq_block
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:13.786729+00:00
-- url     : https://prove2.me/submissions/4bf76f94-fcc5-472e-ab67-cf7917409aa6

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
  | (try unfold copyAt; try unfold lam; try unfold block; first | rfl | omega | ring | norm_num | simp_all | grind)
