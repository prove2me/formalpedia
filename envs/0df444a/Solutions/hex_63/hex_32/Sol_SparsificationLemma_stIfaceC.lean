-- Prove2me | solution 1 for SparsificationLemma.stIfaceC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:08:00.791977+00:00
-- url     : https://prove2.me/submissions/daad5c05-ce09-4820-9e94-eb00e6c9b3bd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_cf.hex_6f.Def_SparsificationLemma_Bound
import Definitions.hex_44.hex_d3.Def_UniformInK_Spars_Step
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_eb.hex_4b.Thm_SparsificationLemma_Bound_bound
import Theorems.hex_18.hex_cc.Thm_SparsificationLemma_stBoundC
import Theorems.hex_19.hex_cc.Thm_UniformInK_Bound_bound
import Theorems.hex_90.hex_4d.Thm_UniformInK_stNodeRootU
import Theorems.hex_9a.hex_76.Thm_UniformInK_stNodeStepU
import Theorems.hex_a2.hex_01.Thm_WidthK_InvK_step
import Theorems.hex_09.hex_f6.Thm_WidthK_Node_bound
import Theorems.hex_73.hex_ae.Thm_WidthK_ProgMain_card_litsBelow
import Theorems.hex_ee.hex_4c.Thm_WidthK_SetAlg_heavy_eq
import Theorems.hex_b5.hex_78.Thm_WidthK_SetAlg_light_eq
import Theorems.hex_cc.hex_4b.Thm_WidthK_stHeavyEq
import Theorems.hex_d8.hex_f6.Thm_WidthK_stLeafCard
import Theorems.hex_70.hex_38.Thm_WidthK_stLightEq
import Theorems.hex_e2.hex_c2.Thm_WidthK_stSatIff


set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Sparsify WidthK WidthK.Prog WidthK.ProgMain UniformInK
namespace SparsificationLemma
theorem _root_.solution : StIfaceC := fun k τ n D θ β hT hD =>
  { root := fun F₀ h => ⟨h, stNodeRootU _ _ _ _ _⟩
    step := fun F₀ F p t j H hN hR => by
      obtain ⟨a, b⟩ := stNodeStepU _ _ _ _ _ _ _ _ _ _ hT.pos hN.2 hR
      exact ⟨⟨hN.1, a⟩, ⟨hN.1, b⟩⟩
    bound := fun F₀ F p t hN => by
      obtain ⟨a, b⟩ := stBoundC _ θ β k τ n F₀ F (litsBelow n) p t hT (card_litsBelow n) (fun C hC => (hN.1 C hC).1) hN.2
      exact ⟨a.trans hD, b⟩
    clause := fun F₀ F p t hN C hC => by
      obtain ⟨C', hC', hs, -⟩ := hN.2.1 C hC
      exact ⟨C', hC', hs⟩
    leaf := fun F₀ F p t hN hL => by
      refine stLeafCard _ θ k n F (litsBelow n) hT.pos (card_litsBelow n) (fun C hC => ?_) hL
      obtain ⟨C', hC', hs, hne⟩ := hN.2.1 C hC
      obtain ⟨a, b, c⟩ := hN.1 C' hC'
      exact ⟨hs.trans a, hne b, (card_le_card hs).trans c⟩
    sat := fun F₀ F p t j H v _ _ => stSatIff _ _ _ _ _
    light_eq := fun F₀ F p t j H hN hR => by
      obtain ⟨-, N, a, h, hI, -⟩ := hN.2
      exact stLightEq _ _ _ _ _ hT.pos hI.red hR.heart
    heavy_eq := fun F₀ F p t j H hN hR => by
      obtain ⟨-, N, a, h, hI, -⟩ := hN.2
      exact stHeavyEq _ _ _ _ _ hI.red hR.heart }
end SparsificationLemma
