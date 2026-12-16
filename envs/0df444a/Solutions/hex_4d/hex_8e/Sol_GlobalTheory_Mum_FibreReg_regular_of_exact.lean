-- Prove2me | solution 1 for GlobalTheory.Mum.FibreReg.regular_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:25:55.414007+00:00
-- url     : https://prove2.me/submissions/32a0e90f-f279-42a0-805f-aee568e11a31

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueIsIntegralOfIntegralAtPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_a2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemNearFibreOfGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.FibreReg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
theorem _root_.solution [Module.Flat A B] (c : B) {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃] (f : N₁ →ₗ[A] N₂) (g : N₂ →ₗ[A] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : ∀ z : B ⊗[A] N₁, c • z = 0 → z = 0) (h₃ : ∀ z : B ⊗[A] N₃, c • z = 0 → z = 0) :
    ∀ z : B ⊗[A] N₂, c • z = 0 → z = 0 := by
  intro z hz
  have hex := _root_.lTensor_exact B hfg hg
  have hinj : Function.Injective (f.lTensor B) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h3 : g.lTensor B z = 0 := by
    apply h₃
    rw [← LinearMap.baseChange_eq_ltensor, ← LinearMap.map_smul, hz, map_zero]
  obtain ⟨w, rfl⟩ := (hex z).mp h3
  have hw : c • w = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.baseChange_eq_ltensor, LinearMap.map_smul, LinearMap.baseChange_eq_ltensor, hz]
  rw [h₁ w hw, map_zero]
