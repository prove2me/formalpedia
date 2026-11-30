-- Prove2me | solution 1 for SplitSat.core3_decides
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:15:56.984573+00:00
-- url     : https://prove2.me/submissions/4f43502e-4a31-4be4-ab2d-d3f03b202215

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d1.hex_4e.Def_SplitSat_Defs
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_08.hex_22.Def_ThreeSatPrinted_ThmEveryDelta
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Mathlib.Tactic
import Definitions.hex_b7.hex_b6.Def_SplitSat_Procedure
import Theorems.hex_d3.hex_fe.Thm_SplitSat_stCore3Eq
import Theorems.hex_1b.hex_e8.Thm_GraphProblems_runs_of_mapIn
import Theorems.hex_e7.hex_71.Thm_Groundwork_DecodeK_decK_enc
import Theorems.hex_51.hex_bf.Thm_Groundwork_DecodeK_length_enc_succ_le
import Theorems.hex_aa.hex_e9.Thm_Groundwork_Decode_length_enc_succ_le
import Theorems.hex_8f.hex_7e.Thm_Groundwork_Decode_satN_toN
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_89.hex_65.Thm_SplitSat_exists_instance
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open SplitSat
open Groundwork Groundwork.Prog Groundwork.Sparsify WidthK.Prog UniformInK Paper Eight Eight.ViaGrouping GraphProblems
namespace SplitSat
theorem _root_.solution {ℓ τ : ℕ} {δ : ℝ} (h : Paper.DecidesInSteps (ThreeSatPrinted.SATCp ℓ τ) δ) : ∃ c : ℕ, Decides3 (core3 ℓ τ) δ c := by
  obtain ⟨c, h⟩ := h
  refine ⟨c * (3 * 2 ^ 3 + 1) ^ c + (3 + 1) * c, fun N ψ hψ hnd => ?_⟩
  obtain ⟨φ, h3, rfl⟩ := exists_instance hψ hnd
  obtain ⟨T, b, hr, hb, hT⟩ := h N φ h3
  refine ⟨T, b, ?_, hb.trans (Decode.satN_toN φ).symm, hT.trans ?_⟩
  swap
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : 1 ≤ (3 * 2 ^ 3 + 1) ^ c := Nat.one_le_pow _ _ (by omega)
    have h2 : c ≤ c * (3 * 2 ^ 3 + 1) ^ c + (3 + 1) * c := (Nat.le_mul_of_pos_right c h1).trans (Nat.le_add_right _ _)
    exact_mod_cast h2
  rw [stCore3Eq] at hr
  have hr' := runs_of_mapIn hr
  have he : DecodeK.decK 3 (Sat3.enc φ) = (N, Decode.toN φ) := DecodeK.decK_enc (k := 3) (by omega) h3.1
  rw [he] at hr'
  refine hr'.mono le_rfl ?_
  have hl : (Sat3.enc φ).length + 1 ≤ (3 * 2 ^ 3 + 1) * (N + 2) ^ (3 + 1) := DecodeK.length_enc_succ_le (k := 3) h3
  calc c * ((Sat3.enc φ).length + 1) ^ c ≤ c * ((3 * 2 ^ 3 + 1) * (N + 2) ^ (3 + 1)) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl c)
    _ = (c * (3 * 2 ^ 3 + 1) ^ c) * (N + 2) ^ ((3 + 1) * c) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ (c * (3 * 2 ^ 3 + 1) ^ c + (3 + 1) * c) * (N + 2) ^ (c * (3 * 2 ^ 3 + 1) ^ c + (3 + 1) * c) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
end SplitSat
