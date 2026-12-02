-- Prove2me | solution 1 for GlobalTheory.specAdj_symm_comp_specMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:47.772168+00:00
-- url     : https://prove2.me/submissions/ab061829-ada8-4f9e-b179-83b8ed51a8b6

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_7e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (T : Scheme.{0}) {R S : CommRingCat.{0}}
    (f : T ⟶ Spec S) (φ : R ⟶ S) :
    ((ΓSpec.adjunction.homEquiv T (op R)).symm (f ≫ Spec.map φ)).unop =
      φ ≫ ((ΓSpec.adjunction.homEquiv T (op S)).symm f).unop := by
  have h := ΓSpec.adjunction.homEquiv_naturality_right_symm (X := T) (Y := op S) (Y' := op R)
    f φ.op
  exact congrArg Quiver.Hom.unop h
end GlobalTheory
