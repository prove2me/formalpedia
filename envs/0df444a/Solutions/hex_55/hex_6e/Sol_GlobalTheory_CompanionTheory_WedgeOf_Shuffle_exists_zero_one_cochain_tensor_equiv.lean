-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WedgeOf.Shuffle.exists_zero_one_cochain_tensor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:57.356418+00:00
-- url     : https://prove2.me/submissions/552d18e8-8b8d-4f7f-8a8b-c17305e7a174

import Mathlib
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
import Definitions.hex_bd.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishing
import Theorems.hex_55.hex_59.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_exists_tensorPi
import Theorems.hex_5d.hex_7c.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_finite_ar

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.WedgeOf
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeOf GlobalTheory.CompanionTheory.WedgeOf.Shuffle
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.WedgeOf.Shuffle
theorem _root_.solution [Finite C] [Quiver.IsThin C] :
    ∃ Φ : C0 F ⊗[R] C1 F ≃ₗ[R] ∀ x : C × Ar C, F.obj x.1 ⊗[R] F.obj x.2.2.1,
      ∀ f g x, Φ (f ⊗ₜ g) x = f x.1 ⊗ₜ g _ _ x.2.2.2 := by
  haveI := finite_ar (C := C)
  obtain ⟨Φ, h⟩ := exists_tensorPi R C (Ar C) (fun x ↦ F.obj x) (fun x ↦ F.obj x.2.1)
  exact ⟨TensorProduct.congr (LinearEquiv.refl R _) (oneCochainsPiArrowsEquiv F) ≪≫ₗ Φ, fun f g x ↦ h _ _ x⟩
end GlobalTheory.CompanionTheory.WedgeOf.Shuffle
