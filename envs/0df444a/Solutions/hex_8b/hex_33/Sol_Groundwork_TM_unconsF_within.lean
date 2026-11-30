-- Prove2me | solution 1 for Groundwork.TM.unconsF_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:51:33.717656+00:00
-- url     : https://prove2.me/submissions/e0133037-f733-4f96-9bb9-893b7011595e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a3.hex_ef.Def_ToTuring_TM_Move
import Definitions.hex_2d.hex_dc.Def_ToTuring_TM_Ops
import Theorems.hex_11.hex_19.Thm_Groundwork_TM_pop1_within
import Theorems.hex_df.hex_6c.Thm_Groundwork_TM_toA_within
import Theorems.hex_9b.hex_92.Thm_Groundwork_TM_toB_within
import Theorems.hex_19.hex_8c.Thm_Groundwork_TM_fromA_within
import Theorems.hex_48.hex_e1.Thm_Groundwork_TM_fromB_within
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_54.hex_7f.Thm_Groundwork_TM_Frag_Within_seq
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



set_option autoImplicit false
section
section
open Groundwork Groundwork.TM
open Turing
variable (x y : V) (M A B N : List Sym)
namespace Groundwork.TM
theorem _root_.solution : unconsF.Within (st (code (.cons x y) ++ M) A B N) (2 * ((code x).length + (code y).length) + 6)
    (st (code x ++ (code y ++ M)) A B N) := by
  have h1 := pop1_within (code x ++ (code y ++ (.R :: M))) A B N .L
  have e : Sym.L :: (code x ++ (code y ++ (.R :: M))) = code (.cons x y) ++ M := by simp [code]
  rw [e] at h1
  have h2 := toA_within x (code y ++ (.R :: M)) A B N
  have h3 := toB_within y (.R :: M) (mirror (code x) ++ A) B N
  have h4 := pop1_within M (mirror (code x) ++ A) (mirror (code y) ++ B) N .R
  have h5 := fromB_within y M (mirror (code x) ++ A) B N
  have h6 := fromA_within x (code y ++ M) A B N
  exact (((((h1.seq h2).seq h3).seq h4).seq h5).seq h6).mono (by omega)
end Groundwork.TM
