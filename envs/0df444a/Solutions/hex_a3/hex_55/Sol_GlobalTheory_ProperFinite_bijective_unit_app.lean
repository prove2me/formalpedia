-- Prove2me | solution 1 for GlobalTheory.ProperFinite.bijective_unit_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:57.029683+00:00
-- url     : https://prove2.me/submissions/155a366a-1ece-45c9-b4b4-f57c9a29e706

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_55.hex_aa.Thm_GlobalTheory_ProperFinite_topIso_inv_appTop
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory GlobalTheory.ProperFinite
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ProperFinite
theorem _root_.solution (π : X' ⟶ X) {U V : X.Opens} [IsIso (π ∣_ U)] (h : V ≤ U) (hV : IsAffineOpen V)
    (G : X.Modules) [G.IsQuasicoherent] :
    Function.Bijective (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app G).app V) := by
  have hi : IsIso (π ∣_ V) := by
    have h₁ : IsIso (π ∣_ U ∣_ (U.ι ⁻¹ᵁ V)) := inferInstance
    have h₂ := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict π U (U.ι ⁻¹ᵁ V))).1 h₁
    rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h] at h₂
  have hV' : IsAffineOpen (π ⁻¹ᵁ V) := by
    have : IsAffine V := hV
    exact IsAffine.of_isIso (π ∣_ V)
  have hb : Function.Bijective (π.appLE V (π ⁻¹ᵁ V) le_rfl) := by
    have h₀ : IsIso (π ∣_ V).appTop := inferInstanceAs (IsIso ((π ∣_ V).app ⊤))
    have h₁ : IsIso (V.topIso.inv ≫ (π ∣_ V).appTop) := inferInstance
    rw [topIso_inv_appTop, ← π.appLE_map le_rfl (eqToHom (π ⁻¹ᵁ V).ι_image_top).op] at h₁
    have := @IsIso.of_isIso_comp_right _ _ _ _ _ (π.appLE V (π ⁻¹ᵁ V) le_rfl)
      (X'.presheaf.map (eqToHom (π ⁻¹ᵁ V).ι_image_top).op) inferInstance h₁
    exact ConcreteCategory.bijective_of_isIso _
  letI := appLEAlgebra π (le_refl (π ⁻¹ᵁ V))
  letI := appLEModule π ((Scheme.Modules.pullback π).obj G) (le_refl (π ⁻¹ᵁ V))
  haveI := appLE_isScalarTower π ((Scheme.Modules.pullback π).obj G) (le_refl (π ⁻¹ᵁ V))
  have hB := isBaseChange_pullbackSections π G hV' hV le_rfl
  have h₁ : Function.Bijective (pullbackSections π G (le_refl (π ⁻¹ᵁ V))) := by
    let e := (TensorProduct.lid Γ(X, V) Γ(G, V)).symm ≪≫ₗ
      (LinearEquiv.ofBijective (Algebra.linearMap Γ(X, V) Γ(X', π ⁻¹ᵁ V)) hb).rTensor Γ(G, V)
    have he : ⇑(pullbackSections π G (le_refl (π ⁻¹ᵁ V))) = hB.equiv ∘ e := funext fun m => by
      change _ = hB.equiv (algebraMap Γ(X, V) Γ(X', π ⁻¹ᵁ V) 1 ⊗ₜ m)
      rw [map_one, hB.equiv_tmul, one_smul]
    rw [he]
    exact hB.equiv.bijective.comp e.bijective
  exact (Function.Bijective.of_comp_iff' (res_bijective_of_eq ((Scheme.Modules.pullback π).obj G)
    (le_refl (π ⁻¹ᵁ V)) rfl) _).1 h₁
end GlobalTheory.ProperFinite
