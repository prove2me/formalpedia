-- Prove2me | solution 1 for GlobalTheory.UnipotentFibration.flipMap_involutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:36.592919+00:00
-- url     : https://prove2.me/submissions/b65d1b9d-4576-4160-875b-a10bd07aae45

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
namespace GlobalTheory.UnipotentFibration
theorem _root_.solution : Function.Involutive (flipMap N) := by
  intro z
  ext <;> simp [flipMap]
end GlobalTheory.UnipotentFibration
