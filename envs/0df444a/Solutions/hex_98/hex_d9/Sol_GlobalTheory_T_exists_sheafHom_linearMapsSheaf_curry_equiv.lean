-- Prove2me | solution 1 for GlobalTheory.T.exists_sheafHom_linearMapsSheaf_curry_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:03:31.598317+00:00
-- url     : https://prove2.me/submissions/c49361c2-c253-42b4-8357-6f4821056a57

import Mathlib
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafHomLinearMapsSheafCurryEquiv
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_1c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafHomLinearMapsSheafCurryEquivStatement
import Theorems.hex_99.hex_10.Thm_GlobalTheory_EtC_homSh_curry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (J : Shv R), ∃ e : ∀ (X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)), (X ⟶ (homSh J).obj (op M)) ≃ (M →ₗ[ULift.{1} R] (X ⟶ J)), (∀ (X : Shv R) (M N : ModuleCat.{1} (ULift.{1} R)) (p : M ⟶ N) (f : X ⟶ (homSh J).obj (op N)), e X M (f ≫ (homSh J).map p.op) = (e X N f) ∘ₗ p.hom) ∧ (∀ (X Y : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (i : X ⟶ Y) (f : Y ⟶ (homSh J).obj (op M)), e X M (i ≫ f) = (Linear.leftComp (ULift.{1} R) J i) ∘ₗ (e Y M f)) := by
  first | (exact @GlobalTheory.EtC.homSh_curry) | (exact GlobalTheory.EtC.homSh_curry) | (intros; apply GlobalTheory.EtC.homSh_curry  <;> assumption)
end _root_.GlobalTheory.T
