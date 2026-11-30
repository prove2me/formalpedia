-- Prove2me | solution 1 for ClauseBound.Alg.GridNet.gridN_sized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:15:48.296423+00:00
-- url     : https://prove2.me/submissions/8ad79515-3df1-4544-b02c-4dc4cfe5da14

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_d6.hex_ca.Def_ClauseBound_Grid_Size
import Definitions.hex_2e.hex_77.Def_ClauseBound_Grid_Expand
import Definitions.hex_ea.hex_17.Def_StepMachines_Math_SideNet
import Definitions.hex_8e.hex_69.Def_ClauseBound_Alg_GridNet
import Theorems.hex_98.hex_ea.Thm_ClauseBound_Alg_GridNet_nParts_mul_nMemb
import Theorems.hex_fd.hex_59.Thm_ClauseBound_Alg_GridNet_abs_gridR_le
import Theorems.hex_78.hex_e3.Thm_ClauseBound_Alg_GridNet_digG_lt
import Theorems.hex_35.hex_79.Thm_ClauseBound_Alg_GridNet_abs_trA_le
import Theorems.hex_22.hex_e4.Thm_ClauseBound_Grid_rowNet_sized_pd
import Theorems.hex_bc.hex_59.Thm_Groundwork_Network_sized_pull_of_le
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_69.hex_a4.Thm_Groundwork_card_words
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.GridNet
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F
variable {P : PiecesF} {pad : U} {h ℓ : ℕ} {A : ℕ → Pieces.Four ℓ}
namespace ClauseBound.Alg.GridNet
theorem _root_.solution (hP : CutsOK P pad h ℓ A) (p d : ℕ) (tr : Bool) (y : ℕ) {B : ℕ} {Rm : Inst (Fin (p * d)) (List Bool)}
    (hR : BoundedInst ℓ B Rm) :
    (gridN P pad p d tr h ℓ y Rm).Sized (P.m * (nParts p d tr * nMemb p d tr ^ 2 * ℓ))
      (nMemb p d tr * B + nMemb p d tr ^ 2 * P.bits h ℓ) := by
  refine Network.sized_pull_of_le _ _ _ _ (ClauseBound.Grid.rowNet_sized_pd hP.m_pos (Fintype.card_fin _) (Fintype.card_fin _) (by simp) _
    (abs_gridR_le tr hR) _ _ (fun ω => hP.factors tr _ (digG_lt hP.cnt_pos d tr y _ _)) (fun ω => (card_words _).le)
    (fun ω => hP.cap_le tr _ (digG_lt hP.cnt_pos d tr y _ _)) (fun ω => hP.abs_top tr _ (digG_lt hP.cnt_pos d tr y _ _))
    (fun ω => hP.abs_bot tr _ (digG_lt hP.cnt_pos d tr y _ _))
    (fun ω => abs_trA_le (hP.abs_A _ (digG_lt hP.cnt_pos d tr y _ _)) tr)) fun _ => ?_
  rw [← nParts_mul_nMemb p d tr]
  refine le_trans (le_of_eq ?_) (Nat.le_mul_of_pos_left _ hP.m_pos)
  ring
end ClauseBound.Alg.GridNet
