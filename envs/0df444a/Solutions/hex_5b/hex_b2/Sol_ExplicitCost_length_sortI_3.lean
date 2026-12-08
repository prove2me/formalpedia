-- Prove2me | solution 3 for ExplicitCost.length_sortI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:37.485663+00:00
-- url     : https://prove2.me/submissions/d651e9c3-71b9-40e6-b697-b80da7b2e9eb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Mathlib.Tactic
import Definitions.hex_6b.hex_71.Def_CountedRecursion_GridLemmas
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
theorem solution (D : PiecesCounted.Data) (lam : ℕ) : ((D.fam lam).I.sort).length = #(D.fam lam).I := by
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
  | (try unfold D.fam; try unfold lam; try unfold I.sort; first | rfl | omega | ring | norm_num | simp_all | grind)
