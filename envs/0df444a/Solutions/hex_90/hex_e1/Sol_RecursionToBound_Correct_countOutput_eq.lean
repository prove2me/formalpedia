-- Prove2me | solution 1 for RecursionToBound.Correct.countOutput_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:34:46.865926+00:00
-- url     : https://prove2.me/submissions/ec138168-fd94-45e3-84b7-3ffed800eab1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_26.hex_32.Def_StepSparsify_Walk
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_44.hex_f6.Def_RecursionWithPieces_Main
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Definitions.hex_5a.hex_72.Def_RecursionToBound_Correct
import Theorems.hex_79.hex_e5.Thm_RecursionToBound_Correct_occ_le_DeltaOf
import Theorems.hex_c9.hex_24.Thm_RecursionToBound_Correct_nSat_eq_cntN
import Theorems.hex_80.hex_ff.Thm_RecursionToBound_Correct_mem_deltas_of
import Theorems.hex_6c.hex_e4.Thm_RecursionToBound_Correct_fitsD_of
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_d5.hex_0e.Thm_PaddedDescent_F_Top_correct
import Theorems.hex_73.hex_a9.Thm_RecursionWithPieces_countAB
import Theorems.hex_23.hex_b7.Thm_SparsificationLemma_StepSparsify_count_no_clause
import Theorems.hex_54.hex_c9.Thm_SparsificationLemma_stLenOfOcc
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
open PaddedDescent.F.Mark (WfL nSat)
open Groundwork.Sparsify (PFml leaves round)
open RecursionToBound.Correct
namespace RecursionToBound.Correct
theorem _root_.solution {Idx : Type} [Enc Idx] {S : Solver Idx} {e : ℕ → ℝ} {C₀ : ℕ} (Q : S.Seq e C₀) {k n l : ℕ} {r : ℕ × ℕ} (pad : U) (x : CNode) (hΦ : IsKCNF k n (out x))
    (hb : SparsificationLemma.StepSparsify.DeltaOf n (out x) ≤ occBound k r) (hn : SparsificationLemma.StepSparsify.DeltaOf n (out x) ≤ n + 1) (hL : 29 * LD (SparsificationLemma.StepSparsify.DeltaOf n (out x)) + 19 ≤ n)
    (hpad : 2 ^ needOutputs S k r (Q.idx l) n ≤ pad.length) : countOutput S k pad (Q.idx l) n x = cntN n (out x) := by
  unfold countOutput
  cases hx : out x with
  | nil => exact (SparsificationLemma.StepSparsify.count_no_clause n).symm
  | cons C Φ =>
    rw [← hx]
    have h2 : 2 ≤ SparsificationLemma.StepSparsify.DeltaOf n (out x) := le_max_left _ _
    have hne : (out x).isEmpty = false := by rw [hx]; rfl
    rw [hne, cond_false]
    have hwf : WfL k n [out x] := by
      intro y hy
      rw [List.mem_singleton.1 hy]
      exact hΦ
    exact (RecursionWithPieces.countAB Idx S (fun i => ∃ l, i = Q.idx l) Q.correct k pad (Q.idx l) n (SparsificationLemma.StepSparsify.DeltaOf n (out x)) (out x) ⟨l, rfl⟩ (Q.K_two l)
      hwf (occ_le_DeltaOf hΦ) (stLenOfOcc k n _ (out x) hΦ (occ_le_DeltaOf hΦ)) h2 hL (fitsD_of S (Q.idx l) (mem_deltas_of h2 hb hn) hpad)).trans (nSat_eq_cntN n _)
end RecursionToBound.Correct
