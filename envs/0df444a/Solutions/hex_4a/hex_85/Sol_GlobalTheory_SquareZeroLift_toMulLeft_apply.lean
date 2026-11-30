-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.toMulLeft_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:53:26.569805+00:00
-- url     : https://prove2.me/submissions/554e4d66-f114-4468-8ad0-81e4eb741014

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
    toMulLeft S g h (algebraMap S _ s) = algebraMap S _ s := by
  simp only [toMulLeft, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
end GlobalTheory.SquareZeroLift
