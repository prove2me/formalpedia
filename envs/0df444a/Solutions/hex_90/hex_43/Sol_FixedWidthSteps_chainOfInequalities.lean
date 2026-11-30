-- Prove2me | solution 1 for FixedWidthSteps.chainOfInequalities
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:18:48.028899+00:00
-- url     : https://prove2.me/submissions/c18cc06f-c449-46ca-aa35-e2bc0edcb8be

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_35.hex_d1.Def_FixedWidthSteps_RouteDefs
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_49.hex_69.Def_GeneralPieces_Num_Between
import Definitions.hex_fc.hex_65.Def_GeneralPieces_Num_Remarks
import Definitions.hex_82.hex_1a.Def_FixedWidthSteps_Numbers
import Theorems.hex_62.hex_fb.Thm_GeneralPieces_Asymptotic_between
import Theorems.hex_d7.hex_14.Thm_GeneralPieces_PartAUse_two_pow_le_logK
import Theorems.hex_7d.hex_0b.Thm_GeneralPieces_PartA_thmRunningTime_a


set_option autoImplicit false
section
section
open FixedWidthSteps
open Groundwork PaddedDescent.F Levels.Gen MainTheoremForms FixedWidth
namespace FixedWidthSteps
theorem _root_.solution : ChainOfInequalities := by
  intro ρ x₀ l hρ hρ1 hx
  have hA := GeneralPieces.PartA.thmRunningTime_a ρ x₀ hρ hρ1 hx
  have hlog : (2 : ℝ) ^ (l + 1) ≤ lg (K x₀ l) := GeneralPieces.PartAUse.two_pow_le_logK hA (by omega) l
  refine ⟨(hA.e_bounds l).1, ?_, one_div_le_one_div_of_le (by positivity) hlog, fun r h1 h2 => GeneralPieces.Asymptotic.between ρ x₀ l r hρ hx h1 h2⟩
  have h : (1 / 2 : ℝ) ^ l ≤ ρ ^ l := pow_le_pow_left₀ (by norm_num) hρ l
  have e : 1 / (2 : ℝ) ^ (l + 1) = 1 / 2 * (1 / 2) ^ l := by rw [pow_succ, one_div_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
end FixedWidthSteps
