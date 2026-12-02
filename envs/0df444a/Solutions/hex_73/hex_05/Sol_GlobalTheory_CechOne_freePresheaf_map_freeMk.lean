-- Prove2me | solution 1 for GlobalTheory.CechOne.freePresheaf_map_freeMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:55:36.683927+00:00
-- url     : https://prove2.me/submissions/757655a1-25c3-4ae2-b3a3-aea903e25852

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution (R : Type) [CommRing R] {P Q : PSh} (α : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((freeP R).map α).app (op U)).hom (ModuleCat.freeMk (ULift.up x)) = ModuleCat.freeMk (ULift.up (α.app (op U) x)) :=
  ModuleCat.free_map_apply _ _
end GlobalTheory.CechOne
