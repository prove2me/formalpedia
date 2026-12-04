-- Prove2me | solution 1 for GlobalTheory.ProperFinite.isFiniteQC_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:00:47.066818+00:00
-- url     : https://prove2.me/submissions/14fd9b6d-efff-4071-8e14-7926d8d32bce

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
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_IsAmpleLB_noetherianSpace
import Theorems.hex_fb.hex_c8.Thm_GlobalTheory_IsAmpleLB_pull_of_isImmersion
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_12.hex_80.Thm_GlobalTheory_QCoh_res_self_ring
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution [IsLocallyNoetherian X] (π : X' ⟶ X) [IsProper π] {L : LB X'}
    (hL : IsAmpleLB L) (E : X'.Modules) [IsFiniteQC E] : IsFiniteQC ((Scheme.Modules.pushforward π).obj E) := by
  refine ⟨inferInstance, fun V hV => ?_⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  have := hL.noetherianSpace
  let j := (π ⁻¹ᵁ V).ι
  let g : (π ⁻¹ᵁ V).toScheme ⟶ Sp Γ(X, V) := π ∣_ V ≫ hV.isoSpec.hom
  have : IsProper g := inferInstanceAs (IsProper (π ∣_ V ≫ hV.isoSpec.hom))
  letI := algebraΓOfHom g
  have hj : IsAmpleLB (L.pull j) := hL.pull_of_isImmersion j
  have hfin := hj.finite_coh (f := g) (fun _ => rfl) (E.restrict j) 0
  have hfin' := Module.Finite.equiv (cohOn.zeroEquiv Γ(X, V) (E.restrict j) ⊤)
  have hle : j ''ᵁ ⊤ ≤ π ⁻¹ᵁ V := (π ⁻¹ᵁ V).ι_image_top.le
  have ha : ∀ r, algebraMap Γ(X, V) Γ((π ⁻¹ᵁ V).toScheme, ⊤) r = π.appLE V (j ''ᵁ ⊤) hle r := fun r => by
    change (π ∣_ V ≫ hV.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X, V)).inv r) = _
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop, ← CommRingCat.comp_apply, Category.assoc,
      Iso.inv_hom_id_assoc, topIso_inv_appTop]
    rfl
  let ρ : Γ((Scheme.Modules.pushforward π).obj E, V) →ₗ[Γ(X, V)] sectionsOn (E.restrict j) ⊤ :=
    { toFun := fun s => (sectionsOn.toΓ (E.restrict j) ⊤).symm (E.presheaf.map (homOfLE hle).op s)
      map_add' := fun s t => (congrArg _ (map_add (E.presheaf.map (homOfLE hle).op).hom s t)).trans (map_add _ _ _)
      map_smul' := fun r s => (sectionsOn.toΓ (E.restrict j) ⊤).injective (by
        rw [sectionsOn.toΓ_smul, RingHom.id_apply, ha]
        change E.presheaf.map (homOfLE hle).op (π.app V r • (show Γ(E, π ⁻¹ᵁ V) from s)) =
          (j.appIso ⊤).inv (restrictGlobal _ ⊤ (π.appLE V (j ''ᵁ ⊤) hle r)) • E.presheaf.map (homOfLE hle).op s
        rw [Scheme.Modules.map_smul, Scheme.Opens.ι_appIso]
        exact congrArg (· • _) (res_self_ring (X := (π ⁻¹ᵁ V).toScheme) le_top _).symm) }
  have hρ : Function.Bijective ρ :=
    (sectionsOn.toΓ (E.restrict j) ⊤).symm.bijective.comp (res_bijective_of_eq E hle (π ⁻¹ᵁ V).ι_image_top)
  exact Module.Finite.equiv (LinearEquiv.ofBijective ρ hρ).symm
end GlobalTheory.ProperFinite
