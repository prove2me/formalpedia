-- Prove2me | solution 2 for GlobalTheory.SquareZeroLift.toAway_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:37.087281+00:00
-- url     : https://prove2.me/submissions/3c345c59-a08d-4529-a7c8-af311be2fbda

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
theorem solution (g : R) (s : S) : toAway S g s = algebraMap S _ s := by 
  rfl
