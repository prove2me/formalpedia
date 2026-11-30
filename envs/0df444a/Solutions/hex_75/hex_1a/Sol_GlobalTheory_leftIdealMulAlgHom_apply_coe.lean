-- Prove2me | solution 1 for GlobalTheory.leftIdealMulAlgHom_apply_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:18.131907+00:00
-- url     : https://prove2.me/submissions/2f4f338e-ee3d-440f-b7e6-5a043bd7d445

import Mathlib
import Definitions.hex_6e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]
namespace GlobalTheory
theorem _root_.solution (e l : Λ) (p : LinearMap.range (LinearMap.mulRight A e)) :
    ((leftIdealMulAlgHom A e l p : LinearMap.range (LinearMap.mulRight A e)) : Λ) = l * p := rfl
end GlobalTheory
