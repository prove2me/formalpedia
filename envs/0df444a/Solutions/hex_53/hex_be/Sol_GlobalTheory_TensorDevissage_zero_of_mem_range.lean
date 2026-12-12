-- Prove2me | solution 1 for GlobalTheory.TensorDevissage.zero_of_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:11:48.795462+00:00
-- url     : https://prove2.me/submissions/c8effaa5-e59c-4319-a1af-7a7789fbd1ad

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
import Theorems.hex_a3.hex_f8.Thm_GlobalTheory_TensorDevissage_comm_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)
namespace GlobalTheory.TensorDevissage
theorem _root_.solution [∀ i, Module.Flat ℤ (B i)] {L L' : Type} [AddCommGroup L]
    [AddCommGroup L'] (g : L' →ₗ[ℤ] L) (hg : Function.Injective g) (h' : JointInj φ L')
    (h : A ⊗[ℤ] L) (hr : ∃ y, LinearMap.lTensor A g y = h)
    (hh : ∀ i, LinearMap.rTensor L (φ i).toAddMonoidHom.toIntLinearMap h = 0) : h = 0 := by
  obtain ⟨h0, rfl⟩ := hr
  rw [h' h0 fun i => ?_, map_zero]
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B i) g hg
  rw [map_zero, ← comm_sq, hh i]
end GlobalTheory.TensorDevissage
