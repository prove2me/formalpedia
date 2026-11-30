-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.toMulRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:53:30.012019+00:00
-- url     : https://prove2.me/submissions/48239e33-1ae6-4764-9fa6-0edd64fd1cda

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
namespace GlobalTheory.SquareZeroLift
theorem _root_.solution (g h : R) (s : S) :
    toMulRight S g h (algebraMap S _ s) = algebraMap S _ s := by
  simp only [toMulRight, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
end GlobalTheory.SquareZeroLift
