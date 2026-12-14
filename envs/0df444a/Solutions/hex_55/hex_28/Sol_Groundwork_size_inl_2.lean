-- Prove2me | solution 2 for Groundwork.size_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:38.932628+00:00
-- url     : https://prove2.me/submissions/6221e3dd-0e4e-4430-8485-8ea16c332c3f

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c0.hex_5c.Def_StepMachineStatements
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
set_option autoImplicit false
section
open Groundwork
variable {α β : Type}
theorem solution [HasSize α] [HasSize β] (a : α) : size (Sum.inl a : α ⊕ β) = size a + 1 := by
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
  | (try unfold size; first | rfl | ring | abel | norm_num | simp_all | grind)
