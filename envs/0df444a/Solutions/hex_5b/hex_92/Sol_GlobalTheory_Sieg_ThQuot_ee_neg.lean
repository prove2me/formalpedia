-- Prove2me | solution 1 for GlobalTheory.Sieg.ThQuot.ee_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:00.397764+00:00
-- url     : https://prove2.me/submissions/7a6d303b-d4d2-4f98-8293-b10eef20929f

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
theorem _root_.solution (z : ℂ) : ee (-z) = (ee z)⁻¹ := by
  unfold ee
  rw [← Complex.exp_neg]; congr 1; ring
end GlobalTheory.Sieg.ThQuot
