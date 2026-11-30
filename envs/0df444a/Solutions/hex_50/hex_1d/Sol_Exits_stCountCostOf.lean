-- Prove2me | solution 1 for Exits.stCountCostOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:16:28.092586+00:00
-- url     : https://prove2.me/submissions/5aaa0535-cc04-456a-b1fc-9362cebc67fc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_71.hex_a3.Def_Exits_AlgDefs
import Definitions.hex_a0.hex_00.Def_Exits_Level
import Definitions.hex_1b.hex_54.Def_Eight_ViaGrouping_Count
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Mathlib.Tactic.Positivity
import Definitions.hex_40.hex_6f.Def_Exits_Count
import Theorems.hex_dd.hex_36.Thm_Exits_COUNT_polyTimeSteps
import Theorems.hex_03.hex_f1.Thm_Eight_ViaGrouping_count_cost_of
import Theorems.hex_b3.hex_b6.Thm_Eight_numSat_nil
import Theorems.hex_32.hex_f9.Thm_Exits_two_le_levelK
import Theorems.hex_ac.hex_62.Thm_Exits_zero_lt_levelG
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_9e.hex_75.Thm_Groundwork_Stepped_const_runs
import Theorems.hex_73.hex_4e.Thm_Groundwork_Stepped_ite_runs_false
import Theorems.hex_64.hex_99.Thm_Groundwork_Stepped_ite_runs_true
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list



set_option autoImplicit false
section
section
open Exits
open Groundwork Groundwork.Prog Groundwork.Stepped Paper Eight Eight.SecNetworks Eight.ViaGrouping
namespace Exits
theorem _root_.solution : StCountCostOf := by
  intro hL hKp hC δ' ℓ hδ' h1 hK hE
  refine ⟨COUNT_polyTimeSteps hKp hC ℓ, ?_⟩
  obtain ⟨A₀, hA₀⟩ := ViaGrouping.count_cost_of hδ' h1 (zero_lt_levelG ℓ) hK
    (hL (levelK ℓ) (δ' / 12) (CLIQUE ℓ) (two_le_levelK ℓ) (by positivity) ((hC ℓ).2.mono hE))
  have hA : (A₀ : ℝ) ≤ ((A₀ + 5 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right A₀ 5
  refine ⟨A₀ + 5, fun Φ hΦ => ?_⟩
  cases hemp : Φ.isEmpty with
  | true =>
    -- «if m = 0 then return 1»
    obtain rfl : Φ = [] := List.isEmpty_iff.1 hemp
    have s0 : size ([] : Formula) = 1 := rfl
    have s1 : size (1 : ℤ) ≤ 2 := by
      rw [size_int]
      exact Nat.succ_le_succ (Nat.size_le.2 (by norm_num))
    have h5 : (1 : ℝ) ≤ ((A₀ + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ A₀ + 5)
    refine ⟨1, ?_, ?_⟩
    · rw [numSat_nil, Nat.cast_one]
      refine (ite_runs_true rfl (const_runs (1 : ℤ) ([] : Formula))).mono le_rfl ?_
      rw [s0, one_pow, mul_one]
      omega
    · rw [List.length_nil, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, Nat.cast_one]
      exact h5
  | false =>
    -- «let m ≥ 1»: line 8
    obtain ⟨T, hrun, hT⟩ := hA₀ Φ hΦ
    have hs1 : 1 ≤ size Φ := by rw [size_list]; omega
    have h2 : size Φ ^ A₀ ≤ size Φ ^ (A₀ + 5) := Nat.pow_le_pow_right hs1 (by omega)
    have h3 : 1 ≤ size Φ ^ (A₀ + 5) := Nat.one_le_pow _ _ hs1
    refine ⟨T, (ite_runs_false hemp hrun).mono le_rfl ?_, hT.trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩
    calc A₀ * size Φ ^ A₀ + 1 ≤ A₀ * size Φ ^ (A₀ + 5) + 5 * size Φ ^ (A₀ + 5) := Nat.add_le_add (Nat.mul_le_mul_left _ h2) (by omega)
      _ = (A₀ + 5) * size Φ ^ (A₀ + 5) := (Nat.add_mul _ _ _).symm
end Exits
