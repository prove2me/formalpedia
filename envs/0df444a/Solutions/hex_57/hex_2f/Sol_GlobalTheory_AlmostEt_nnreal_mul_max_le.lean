-- Prove2me | solution 1 for GlobalTheory.AlmostEt.nnreal_mul_max_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:42.961645+00:00
-- url     : https://prove2.me/submissions/4a99b5d8-89bf-4db8-a581-1b62c3d45f83

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLeStatement
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsImprovedApproxKummerGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
namespace GlobalTheory.AlmostEt
theorem _root_.solution (a b c : ℝ≥0) (hc : c ≤ 1) : c * max a b ≤ max a (c * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact (mul_le_of_le_one_left (by positivity) hc).trans (le_max_left _ _)
end GlobalTheory.AlmostEt
