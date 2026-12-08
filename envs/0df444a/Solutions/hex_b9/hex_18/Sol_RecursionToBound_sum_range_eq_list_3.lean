-- Prove2me | solution 3 for RecursionToBound.sum_range_eq_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:38.440763+00:00
-- url     : https://prove2.me/submissions/0bc732c8-63fc-4144-9558-4c79f3976415

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Theorems.hex_e7.hex_a6.Thm_ClauseBound_Boson_Dual_sum_range_eq_list
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open RecursionToBound
open Finset SparsificationLemma
theorem solution (f : ℕ → ℕ) (k : ℕ) : ∑ j ∈ range k, f j = ((List.range k).map f).sum := by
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
  | (try unfold range; try unfold List.range; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
