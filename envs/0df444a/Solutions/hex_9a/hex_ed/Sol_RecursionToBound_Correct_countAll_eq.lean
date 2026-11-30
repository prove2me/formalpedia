-- Prove2me | solution 1 for RecursionToBound.Correct.countAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:51:34.15236+00:00
-- url     : https://prove2.me/submissions/afd2170e-8d9d-440f-85e3-4b68e89eda4d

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
import Theorems.hex_1e.hex_c6.Thm_RecursionToBound_Correct_depth_le
import Theorems.hex_b2.hex_82.Thm_RecursionToBound_Correct_walk_eq
import Theorems.hex_90.hex_e1.Thm_RecursionToBound_Correct_countOutput_eq
import Theorems.hex_93.hex_08.Thm_RecursionToBound_Correct_numSat_le
import Theorems.hex_c7.hex_d4.Thm_RecursionToBound_Correct_numSat_of_nil
import Theorems.hex_3c.hex_1c.Thm_RecursionToBound_Correct_length_le_inLen
import Theorems.hex_fa.hex_8c.Thm_CountKSat_CountTop_numSat_le
import Theorems.hex_9d.hex_4f.Thm_CountKSat_CountTop_numSat_of_nil
import Theorems.hex_e5.hex_5f.Thm_CountKSat_stCntToN
import Theorems.hex_87.hex_32.Thm_GeneralPieces_Pcs_Le_sum
import Theorems.hex_96.hex_d6.Thm_GeneralPieces_Ring_mem_toN
import Theorems.hex_f0.hex_a1.Thm_GeneralPieces_Series_cf_add
import Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
import Theorems.hex_c1.hex_de.Thm_GeneralPieces_Series_cf_smul
import Theorems.hex_3f.hex_52.Thm_GeneralPieces_Series_cf_sub
import Theorems.hex_50.hex_0d.Thm_GeneralPieces_Series_cf_zero
import Theorems.hex_13.hex_00.Thm_GeneralPieces_Trim_length_bitsOf
import Theorems.hex_eb.hex_3e.Thm_GeneralPieces_Trim_length_rep
import Theorems.hex_88.hex_5b.Thm_Groundwork_Decode_length_toN
import Theorems.hex_b4.hex_1b.Thm_Groundwork_Decode_mem_toN
import Theorems.hex_cc.hex_2e.Thm_Groundwork_Decode_nil_mem_toN
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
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
import Theorems.hex_1d.hex_95.Thm_RecursionToBound_Eps_le_one
import Theorems.hex_36.hex_57.Thm_RecursionToBound_Eps_one_le_alpha
import Theorems.hex_89.hex_07.Thm_RecursionToBound_Eps_pos
import Theorems.hex_f8.hex_41.Thm_RecursionToBound_ownDeltaIsBounded
import Theorems.hex_db.hex_f1.Thm_RecursionToBound_walkTreeIsSparsify
import Theorems.hex_fd.hex_ad.Thm_SparsificationLemma_Cal_sparsABC
import Theorems.hex_7f.hex_32.Thm_SparsificationLemma_Cal_stAlpha
import Theorems.hex_51.hex_52.Thm_SparsificationLemma_StepSparsify_count_eq_sum
import Theorems.hex_d3.hex_b7.Thm_SparsificationLemma_StepSparsify_one_le_alpha
import Theorems.hex_8c.hex_a3.Thm_SparsificationLemma_StepSparsify_outputs_le
import Theorems.hex_46.hex_0c.Thm_SparsificationLemma_StepSparsify_sparsABC
import Theorems.hex_03.hex_a2.Thm_SparsificationLemma_stNoTaut
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local simp] GeneralPieces.Series.cf_add
attribute [local simp] GeneralPieces.Series.cf_neg
attribute [local simp] GeneralPieces.Series.cf_smul
attribute [local simp] GeneralPieces.Series.cf_sub
attribute [local simp] GeneralPieces.Series.cf_zero
attribute [local simp] GeneralPieces.Trim.length_bitsOf
attribute [local simp] GeneralPieces.Trim.length_rep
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
open RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
open PaddedDescent.F.Mark (WfL nSat)
open Groundwork.Sparsify (PFml leaves round)
open RecursionToBound.Correct
namespace RecursionToBound.Correct
theorem _root_.solution {Idx : Type} [Enc Idx] {S : Solver Idx} {e : ℕ → ℝ} {C₀ : ℕ} (Q : S.Seq e C₀) {k n l : ℕ} {r : ℕ × ℕ} (φ : CNF n) (pad : U) (hk : 3 ≤ k) (hφ : SatK.IsKCNF k φ)
    (hr1 : 0 < r.1) (hr2 : 0 < r.2) (hΔ : ∀ Δ : ℕ, 2 ≤ Δ → Δ ≤ occBound k r → Δ ≤ n + 1 ∧ 29 * LD Δ + 19 ≤ n)
    (hpad : 2 ^ (needOutputs S k r (Q.idx l) n + needWalk k r n) ≤ pad.length) :
    countAll S k r (Q.idx l) (List.replicate n (), Decode.toN φ) pad = SatK.numSat φ := by
  unfold countAll
  dsimp only
  rw [List.length_replicate]
  have hnilψ : hasNil (Decode.toN φ) = true ↔ [] ∈ φ := by
    rw [← Decode.nil_mem_toN]
    simp [hasNil, List.any_eq_true]
  by_cases hnil : [] ∈ φ
  · rw [hnilψ.2 hnil, cond_true, numSat_of_nil hnil]
  · have hn' : hasNil (Decode.toN φ) = false := by
      rw [← Bool.not_eq_true]
      exact fun h => hnil (hnilψ.1 h)
    rw [hn', cond_false]
    have h0 := Eps.pos hr1 hr2
    have h1 := Eps.le_one r
    obtain ⟨-, -, hα, -, -⟩ := Cal.stAlpha k (epsOf r) hk h0 h1
    have hψ0 : IsKCNF k n (Decode.toN φ) := by
      intro D hD'
      obtain ⟨⟨C, hC, hl⟩, h⟩ := Decode.mem_toN hD'
      refine ⟨?_, hl ▸ hφ.1 C hC, h⟩
      rintro rfl
      exact hnil ((Decode.nil_mem_toN φ).1 hD')
    have hψ : IsKCNF k n (noTaut (Decode.toN φ)) := (stNoTaut _).2.1 k n hψ0
    have hm : (noTaut (Decode.toN φ)).length ≤ inLen k n :=
      (List.length_filter_le _ _).trans (by rw [Decode.length_toN]; exact length_le_inLen (by omega) hφ)
    have hpa : 2 ^ needOutputs S k r (Q.idx l) n ≤ pad.length := (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)).trans hpad
    have hpw : ∀ a : ℕ, a ≤ needWalk k r n → 2 ^ a ≤ pad.length := fun a ha =>
      (Nat.pow_le_pow_right (by norm_num) (ha.trans (Nat.le_add_left _ _))).trans hpad
    have hout := walkTreeIsSparsify k n (bsumU (32 * Cal.alphaC k (epsOf r)) k * n) r (Decode.toN φ) hk hr1 hr2 hψ0
      (depth_le (Eps.one_le_alpha hk hr1 hr2) (by omega) n)
    unfold thresholds at hout ⊢
    obtain ⟨L, hL⟩ : ∃ L, L = leaves (stepC (Cal.thetaC (Cal.alphaC k (epsOf r))) k) (bsumU (32 * Cal.alphaC k (epsOf r)) k * n) (rootC (List.replicate n (), noTaut (Decode.toN φ))) := ⟨_, rfl⟩
    rw [← hL] at hout
    have hval : ∀ x ∈ L, countOutput S k pad (Q.idx l) n x = cntN n (out x) := by
      intro x hx
      have hmem : out x ∈ Cal.sparsify k n (epsOf r) (Decode.toN φ) := by
        rw [← hout]
        exact List.mem_map.2 ⟨x, hx, rfl⟩
      have hb := ownDeltaIsBounded k n r (Decode.toN φ) hk hr1 hr2 hψ0 (out x) hmem
      obtain ⟨c1, c2⟩ := hΔ (SparsificationLemma.StepSparsify.DeltaOf n (out x)) (le_max_left _ _) hb
      exact countOutput_eq Q pad x ((SparsificationLemma.StepSparsify.sparsABC k n (epsOf r) (Decode.toN φ) hk h0 h1 hψ0).1 _ hmem).1 hb c1 c2 hpa
    have hsum : (L.map (countOutput S k pad (Q.idx l) n)).sum = SatK.numSat φ := by
      calc (L.map (countOutput S k pad (Q.idx l) n)).sum = (L.map fun x => cntN n (out x)).sum := by rw [List.map_congr_left hval]
        _ = ((L.map out).map (cntN n)).sum := by simp only [List.map_map, Function.comp_def]
        _ = cntN n (Decode.toN φ) := by
          rw [hout]
          exact (SparsificationLemma.StepSparsify.count_eq_sum hk h0 h1 hψ0).symm
        _ = _ := stCntToN n φ
    have hlen : L.length ≤ 2 ^ ⌈epsOf r * (n : ℚ)⌉₊ := by
      have a1 := SparsificationLemma.StepSparsify.outputs_le hk h0 h1 hψ0
      rw [← hout, List.length_map] at a1
      have a2 : ((epsOf r : ℚ) : ℝ) * (n : ℝ) ≤ ((⌈epsOf r * (n : ℚ)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_ceil (epsOf r * (n : ℚ))
      have a3 : (L.length : ℝ) ≤ ((2 ^ ⌈epsOf r * (n : ℚ)⌉₊ : ℕ) : ℝ) := by
        calc (L.length : ℝ) ≤ (2 : ℝ) ^ (((epsOf r : ℚ) : ℝ) * (n : ℝ)) := a1
          _ ≤ (2 : ℝ) ^ ((⌈epsOf r * (n : ℚ)⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two a2
          _ = _ := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact_mod_cast a3
    have hrounds : 2 * L.length ≤ pad.length + 1 := by
      have b1 := hpw (⌈epsOf r * (n : ℚ)⌉₊ + 2) (by unfold needWalk; omega)
      rw [pow_add] at b1
      omega
    have hstack : stackLenCU k (32 * Cal.alphaC k (epsOf r)) n (inLen k n) ≤ pad.length :=
      (Nat.lt_size_self _).le.trans (hpw _ (by unfold needWalk; omega))
    have hlt : (L.map (countOutput S k pad (Q.idx l) n)).sum < 2 ^ (n + 1) := by
      rw [hsum]
      exact (numSat_le φ).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
    rw [hL] at hrounds hlt hsum
    rw [walk_eq (by omega) hα hψ hm pad _ hrounds hstack hlt, hsum]
end RecursionToBound.Correct
