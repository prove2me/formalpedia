-- Prove2me | solution 2 for Groundwork.TM.st4_t2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:24.57313+00:00
-- url     : https://prove2.me/submissions/747c6b16-8de3-4d7c-8c41-a3a62895ecfa

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_03.hex_13.Def_ToTuring_TM_Rename
import Definitions.hex_f7.hex_58.Def_ToTuring_TM_Stacks
import Definitions.hex_a3.hex_ef.Def_ToTuring_TM_Move
set_option autoImplicit false
section
section
open Groundwork Groundwork.TM
open Turing
variable (A B₁ B₂ C W : List Sym)
theorem solution : st4 A B₁ B₂ C .t2 = B₂ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold st4; first | rfl | ring | abel | norm_num | simp_all | grind)
