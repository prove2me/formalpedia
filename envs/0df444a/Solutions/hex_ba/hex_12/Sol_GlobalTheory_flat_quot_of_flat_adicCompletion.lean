-- Prove2me | solution 1 for GlobalTheory.flat_quot_of_flat_adicCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:03.802976+00:00
-- url     : https://prove2.me/submissions/2f18512c-0be6-4250-ac0b-8444e047c6e1

import Mathlib
import Definitions.hex_88.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) := by
  intro A _ f M _ _ hflat
  set I : Ideal A := Ideal.span {f}
  let φ : AdicCompletion I A →ₐ[A] A ⧸ I :=
    (Ideal.quotientEquivAlgOfEq A (pow_one I)).toAlgHom.comp (AdicCompletion.evalₐ I 1)
  letI : Algebra (AdicCompletion I A) (A ⧸ I) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower A (AdicCompletion I A) (A ⧸ I) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    exact (φ.commutes a).symm
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange A (AdicCompletion I A) (A ⧸ I) (A ⧸ I) M
  haveI : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[AdicCompletion I A] (AdicCompletion I A ⊗[A] M)) := inferInstance
  exact Module.Flat.of_linearEquiv e.symm
end GlobalTheory
