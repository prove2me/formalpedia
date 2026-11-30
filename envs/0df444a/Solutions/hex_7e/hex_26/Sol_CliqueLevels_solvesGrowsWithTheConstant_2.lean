-- Prove2me | solution 2 for CliqueLevels.solvesGrowsWithTheConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:13:57.636006+00:00
-- url     : https://prove2.me/submissions/058ce082-1de2-4835-8b23-06fd8d415a4a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_bb.Def_CountedToPadded_GenLevelsDefs
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_0b.hex_47.Def_CountedToPadded_GenLevels
import Theorems.hex_15.hex_e5.Thm_CliqueLevels_Proof_factor_mono
import Theorems.hex_e3.hex_71.Thm_CliqueLevels_Proof_bound_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans


set_option autoImplicit false
section
section
open CliqueLevels
open Groundwork Printed Proof
namespace CliqueLevels
theorem _root_.solution : SolvesGrowsWithTheConstant := by
  intro M K e C₀ C₁ hK h
  refine ⟨fun hS l lam B W hl hB hW => ?_, fun hS l lam B W hl hB hW => ?_⟩
  · obtain ⟨T, S, hr, hT, hSz⟩ := hS l lam B W hl hB hW
    exact ⟨T, S, hr, hT.trans (bound_mono (hK l) hl h), hSz.trans (bound_mono (hK l) hl h)⟩
  · obtain ⟨T, S, hr, hT, hSz⟩ := hS l lam B W hl hB hW
    exact ⟨T, S, hr, hT.trans (bound_mono (hK l) hl h), hSz.trans (factor_mono (hK l) hl h)⟩
end CliqueLevels
