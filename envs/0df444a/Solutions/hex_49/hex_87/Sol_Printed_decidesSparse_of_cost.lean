-- Prove2me | solution 1 for Printed.decidesSparse_of_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:13:27.190648+00:00
-- url     : https://prove2.me/submissions/5e3b43c9-6240-43a3-9c17-3612a7ba53b8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_62.hex_bc.Def_Printed_Count
import Mathlib.Tactic
import Definitions.hex_51.hex_75.Def_Printed_Proof
import Theorems.hex_f7.hex_1a.Thm_Eight_numSat_pos_iff
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Printed
open Groundwork Groundwork.Prog Eight Eight.SecNetworks Paper QueryMachines
namespace Printed
theorem _root_.solution {δ' : ℝ} {M A : ℕ} {Mc : StepMachine Formula ℤ}
    (h : ∀ Φ : Formula, (∀ C ∈ Φ, C.length ≤ 3) → ∃ T : ℕ, Mc.Runs Φ T (A * size Φ ^ A) (numSat Φ) ∧ (T : ℝ) ≤ A * (2 : ℝ) ^ (δ' * Φ.length)) :
    Suffices.DecidesSparse δ' M Mc A := by
  intro n Φ hΦ _
  obtain ⟨T, hr, hT⟩ := h Φ fun C hC => (hΦ C hC).2.1
  exact ⟨T, _, hr.mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)), by rw [Nat.cast_pos]; exact Eight.numSat_pos_iff Φ,
    hT.trans (le_add_of_nonneg_right (by positivity))⟩
end Printed
