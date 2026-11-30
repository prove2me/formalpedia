-- Prove2me | solution 1 for Eight.color_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:38:25.664084+00:00
-- url     : https://prove2.me/submissions/099600ae-8f19-4636-ba42-8343eb021612

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c4.hex_35.Def_GraphProblemsStatement
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_86.hex_2d.Def_Eight_Cor_Defs
import Definitions.hex_65.hex_0a.Def_Eight_Level_End
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_72.hex_33.Def_KSatStatement
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_59.hex_b5.Def_SparsifyWidthK_DefsProg
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_af.hex_13.Def_GraphProblems_Sized
import Definitions.hex_69.hex_d4.Def_GraphProblems_ColorTM
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Definitions.hex_e9.hex_11.Def_GraphProblems_Blocks
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Mathlib.Tactic
import Definitions.hex_8a.hex_7b.Def_Eight_Cor_Graph
import Theorems.hex_df.hex_cf.Thm_CountKSat_EndLemmas_CountsTM_mono
import Theorems.hex_ec.hex_82.Thm_GraphProblems_cntN_dedup
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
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
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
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
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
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
attribute [local simp] Groundwork.TM.update_withIO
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
open Eight
open Groundwork Groundwork.Prog Groundwork.Stepped Paper CountKSat GraphProblems Finset Turing
namespace Eight
theorem _root_.solution (hR1 : StRead1) (hSh : StShapeColor) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} {E : Stepped (List Unit × Fml) (List Bool)} {c : ℕ} (hc : Serves E (max k 2) (δ / k) c)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ T : ℕ, (Stepped.mapIn (readC k) E).Runs (code G) T ((c * k ^ c + c) * (n + 2) ^ (c * k ^ c + c)) (SatK.binary (n * k) (cntN (n * k) (colorF k n (matrix G)))) ∧
      (T : ℝ) ≤ ((c * k ^ c + c : ℕ) : ℝ) * (2 : ℝ) ^ (δ * n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨T, hr, hT⟩ := hc (n * k) (colorF k n (matrix G)).dedup (fun C hC => hSh k n (matrix G) C (List.mem_dedup.1 hC)) (List.nodup_dedup _)
  have hread : readC k (code G) = (List.replicate (n * k) (), (colorF k n (matrix G)).dedup) := by
    simp [readC, hR1 n G]
  rw [← hread] at hr
  have hrun := Stepped.mapIn_runs hr
  rw [cntN_dedup] at hrun
  have hc1 : c ≤ c * k ^ c := Nat.le_mul_of_pos_right c (Nat.pow_pos hk)
  refine ⟨T, hrun.mono le_rfl ?_, hT.trans ?_⟩
  · calc c * (n * k + 2) ^ c ≤ c * (k * (n + 2)) ^ c := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ c)
          nlinarith
      _ = c * k ^ c * (n + 2) ^ c := by rw [mul_pow, mul_assoc]
      _ ≤ (c * k ^ c + c) * (n + 2) ^ (c * k ^ c + c) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  · have e1 : δ / k * ((n * k : ℕ) : ℝ) = δ * n := by
      push_cast
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hc1.trans (Nat.le_add_right _ _)
end Eight
