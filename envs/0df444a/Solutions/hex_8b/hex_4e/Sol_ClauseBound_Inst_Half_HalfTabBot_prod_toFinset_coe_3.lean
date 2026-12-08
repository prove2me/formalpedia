-- Prove2me | solution 3 for ClauseBound.Inst.Half.HalfTabBot.prod_toFinset_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:45:22.070289+00:00
-- url     : https://prove2.me/submissions/2716b7b6-286d-4025-9b61-813fcbb0c7d0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_67.hex_33.Def_ClauseBound_Inst_HalfTabSpec
import Definitions.hex_36.hex_b4.Def_ClauseBound_Boson_Half
import Definitions.hex_ef.hex_6c.Def_ClauseBound_Inst_HalfTabBot
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Inst.Rec ClauseBound.Boson
open ClauseBound.Inst.Half.HalfTabBot
theorem solution (ν : List ℕ) (g : ℕ → ℤ) : ∏ k ∈ (ν : Multiset ℕ).toFinset, g k = (ν.dedup.map g).prod := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toFinset; try unfold dedup.map; try unfold prod; first | rfl | simp_all | ring | omega | grind | aesop)
