-- Prove2me | solution 3 for Groundwork.sum_range_eq_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:11.096949+00:00
-- url     : https://prove2.me/submissions/4e16eaca-edd1-4941-9869-f6e4c86ed67a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open Groundwork
variable {α : Type} [Enc α]
theorem solution (R : ℕ) (f : ℕ → ℕ) : ∑ q ∈ Finset.range R, f q = ((List.range R).map f).sum := by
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
  | (try unfold Finset.range; try unfold List.range; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
