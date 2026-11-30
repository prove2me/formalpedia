-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.toMulRight_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:01.958923+00:00
-- url     : https://prove2.me/submissions/95742f9d-aa0b-4453-8e02-e85fb7d9b710

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_SquareZeroLift_toMulRight_apply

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
theorem _root_.solution (g h : R) : (toMulRight S g h).comp (toAway S h) = toAway S (g * h) :=
  AlgHom.ext fun s => toMulRight_apply S g h s
end GlobalTheory.SquareZeroLift
