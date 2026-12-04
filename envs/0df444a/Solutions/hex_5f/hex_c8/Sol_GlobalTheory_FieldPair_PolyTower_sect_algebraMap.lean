-- Prove2me | solution 1 for GlobalTheory.FieldPair.PolyTower.sect_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:55.361822+00:00
-- url     : https://prove2.me/submissions/ace4d7ec-feeb-446b-9c20-6dcccb440d16

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
open GlobalTheory.FieldPair.PolyTower
variable (R : Subring K) [IsLocalRing R] (r : ℕ)
namespace GlobalTheory.FieldPair.PolyTower
theorem _root_.solution (x : MvPolynomial (Fin r) R) :
    sect R r (algebraMap _ (topRing R r) x) = MvPolynomial.constantCoeff x :=
  IsLocalization.lift_eq _ _
end GlobalTheory.FieldPair.PolyTower
