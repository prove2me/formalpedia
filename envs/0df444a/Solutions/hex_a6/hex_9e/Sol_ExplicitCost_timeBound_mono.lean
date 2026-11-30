-- Prove2me | solution 1 for ExplicitCost.timeBound_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:16:25.3564+00:00
-- url     : https://prove2.me/submissions/bc4ff037-7fa4-413a-a1dc-05cc507851f3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Mathlib.Tactic
import Definitions.hex_db.hex_e2.Def_CountedRecursion_EndBounds
import Theorems.hex_9f.hex_ad.Thm_ExplicitCost_base_ge

set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
namespace ExplicitCost
theorem _root_.solution (ρ : ℝ) {x₀ : ℕ} (hx : 18 ≤ x₀) (l : ℕ) {lam B : ℕ} (hlam : 1 ≤ lam) (hB : 1 ≤ B) {C C' : ℕ} (h : C ≤ C') : timeBound ρ x₀ C l lam B ≤ timeBound ρ x₀ C' l lam B := by
  have hX := base_ge hx l hlam hB
  unfold timeBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ h)) (by positivity)
end ExplicitCost
