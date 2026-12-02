-- Prove2me | solution 1 for GlobalTheory.CartanStep.altCx_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:34.669991+00:00
-- url     : https://prove2.me/submissions/e8ae7966-45b4-467b-83e5-542336ca5e89

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanStep
variable {T : Type 1} [Category.{0} T]
namespace GlobalTheory.CartanStep
theorem _root_.solution (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) (y : F.obj (X.obj (SimplexCategory.mk 0))) :
    (altCx X F).d 1 2 ((altCx X F).d 0 1 y) = 0 :=
  ConcreteCategory.congr_hom ((altCx X F).d_comp_d 0 1 2) y
end GlobalTheory.CartanStep
