-- Prove2me | solution 1 for GlobalTheory.Sieg.ThQuot.multipliable_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:52.653989+00:00
-- url     : https://prove2.me/submissions/b2cf18b7-82dc-4b56-87c9-937f8bc218e8

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.ThQuot
namespace GlobalTheory.Sieg.ThQuot
theorem _root_.solution {q : ℂ} (hq : ‖q‖ < 1) (t : ℂ) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1) * t) := by
  have h : Summable (fun n : ℕ => -(q ^ (n + 1) * t)) := by
    have h0 := (summable_geometric_of_norm_lt_one hq).mul_right (q * t)
    refine h0.neg.congr fun n => ?_
    ring
  simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable h
end GlobalTheory.Sieg.ThQuot
