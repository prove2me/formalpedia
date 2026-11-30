-- Prove2me | solution 1 for PrintedOrder.tiedFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:49:15.368233+00:00
-- url     : https://prove2.me/submissions/c33dcd9e-89db-49c6-a2d9-1d47321ae338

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
import Theorems.hex_d7.hex_37.Thm_PrintedOrder_countsFrom
import Theorems.hex_df.hex_cf.Thm_CountKSat_EndLemmas_CountsTM_mono
import Theorems.hex_51.hex_9c.Thm_CountKSat_stHostW
import Theorems.hex_51.hex_bf.Thm_Groundwork_DecodeK_length_enc_succ_le
import Theorems.hex_aa.hex_e9.Thm_Groundwork_Decode_length_enc_succ_le
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_66.hex_ce.Thm_SplitCount_counts_of_simulation
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open PrintedOrder
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ SplitCount
open scoped NNReal
namespace PrintedOrder
theorem _root_.solution : SplitCount.StStepTwo → SplitCount.StTiedTM := by
  intro h2 k hk δ hδ
  obtain ⟨ℓ, τ, ⟨hI⟩, c₁, h⟩ := countsFrom h2 k hk (δ / 2) (by positivity)
  have := hI
  obtain ⟨N', q, hfin, hP⟩ := stHostW (COUNTsplit k ℓ τ)
  have hP' : ∀ (x w : List Bool) (T S : ℕ), (COUNTsplit k ℓ τ).Runs x T S w →
      Nonempty (Turing.TM2OutputsInTime N'.tm (x.map N'.inputAlphabet.invFun) (some (w.map N'.outputAlphabet.invFun)) (q * (T + 1) * (x.length + S + 1) ^ q)) :=
    fun x w T S r => hP x T S w r
  obtain ⟨C, hC⟩ := counts_of_simulation hδ (COUNTsplit k ℓ τ) N' q hP' c₁ _ _ (fun n φ h => DecodeK.length_enc_succ_le h) h
  refine ⟨ℓ, τ, N', max c₁ C, q, hfin, ⟨hI⟩, fun n φ h3 => ?_, hP', ?_⟩
  · obtain ⟨T, r, hT⟩ := h n φ h3
    refine ⟨T, r.mono le_rfl (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))), hT.trans ?_⟩
    have hn0 : (0 : ℝ) ≤ δ * n := by positivity
    exact mul_le_mul (by exact_mod_cast le_max_left c₁ C) (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity) (by positivity)
  · exact EndLemmas.CountsTM.mono hC fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right c₁ C) (by positivity))
end PrintedOrder
