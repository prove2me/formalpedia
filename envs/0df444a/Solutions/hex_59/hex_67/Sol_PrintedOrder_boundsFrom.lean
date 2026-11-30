-- Prove2me | solution 1 for PrintedOrder.boundsFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:12:24.899054+00:00
-- url     : https://prove2.me/submissions/7fd62d02-4d69-4fc0-970f-e65783194a0f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_f4.Def_PrintedOrder_Defs
import Definitions.hex_e0.hex_67.Def_PrintedOrder_AddUp
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_a1.hex_ca.Def_PrintedOrder_Counting
import Theorems.hex_de.hex_7e.Thm_CountKSat_stProgC
import Theorems.hex_54.hex_82.Thm_CountKSat_stRootCount
import Theorems.hex_a8.hex_32.Thm_CountKSat_stSumLeaves
import Theorems.hex_c6.hex_1a.Thm_SplitCount_sparsifiesPlain_of
import Theorems.hex_37.hex_40.Thm_WidthK_stExistsTau


set_option autoImplicit false
section
section
open PrintedOrder
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ SplitCount
open scoped NNReal
namespace PrintedOrder
theorem _root_.solution : StStepAdds → StBounds := fun hS k _ hε => by
  obtain ⟨τ, -, h4, hτ⟩ := WidthK.stExistsTau k 0 _ hε
  have hsp := sparsifiesPlain_of (stProgC hS stRootCount stSumLeaves τ k _ (by omega) hτ)
  refine ⟨τ, WidthK.bsum τ k, WidthK.leafC τ k + k * WidthK.bsum τ k + 1, 2 ^ k + k * WidthK.bsum τ k + 1, fun n ψ hψ => ?_⟩
  obtain ⟨t1, t2, -, t4⟩ := hsp n ψ hψ
  exact ⟨t1, t2, t4⟩
end PrintedOrder
