-- Prove2me | solution 1 for GlobalTheory.EtC.homSh_curry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:59:16.541643+00:00
-- url     : https://prove2.me/submissions/8a9957ef-8c64-42b4-a98e-a415c15a0e3b

import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafHomLinearMapsSheafCurryEquiv
import Theorems.hex_ca.hex_ca.Thm_GlobalTheory_EtC_homShEquiv_natural_left
import Theorems.hex_a4.hex_0c.Thm_GlobalTheory_EtC_homShEquiv_natural_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (J : Shv R), ∃ e : ∀ (X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)), (X ⟶ (homSh J).obj (op M)) ≃ (M →ₗ[ULift.{1} R] (X ⟶ J)), (∀ (X : Shv R) (M N : ModuleCat.{1} (ULift.{1} R)) (p : M ⟶ N) (f : X ⟶ (homSh J).obj (op N)), e X M (f ≫ (homSh J).map p.op) = (e X N f) ∘ₗ p.hom) ∧ (∀ (X Y : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (i : X ⟶ Y) (f : Y ⟶ (homSh J).obj (op M)), e X M (i ≫ f) = (Linear.leftComp (ULift.{1} R) J i) ∘ₗ (e Y M f)) :=
  fun _ _ J => ⟨homShEquiv J, homShEquiv_natural_left J, fun X Y M i f => homShEquiv_natural_right J X Y M i f⟩
end GlobalTheory.EtC
