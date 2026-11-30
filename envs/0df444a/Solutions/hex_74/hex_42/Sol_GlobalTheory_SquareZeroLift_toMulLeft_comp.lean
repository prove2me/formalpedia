-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.toMulLeft_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:02.443429+00:00
-- url     : https://prove2.me/submissions/961eb61f-f457-485d-a7ec-a75255e9f738

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
import Theorems.hex_4a.hex_85.Thm_GlobalTheory_SquareZeroLift_toMulLeft_apply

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
theorem _root_.solution (g h : R) : (toMulLeft S g h).comp (toAway S g) = toAway S (g * h) :=
  AlgHom.ext fun s => toMulLeft_apply S g h s
end GlobalTheory.SquareZeroLift
