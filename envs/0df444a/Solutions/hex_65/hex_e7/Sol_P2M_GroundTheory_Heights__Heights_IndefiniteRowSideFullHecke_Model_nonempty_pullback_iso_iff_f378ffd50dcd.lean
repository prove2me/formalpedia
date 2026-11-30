-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:24.730127+00:00
-- url     : https://prove2.me/submissions/190fc8cd-1161-4674-b946-fc3113421073

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_24.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
theorem _root_.solution {W X : Scheme.{u}} (q : W ⟶ X) (U : X.Opens)
    (a : W ⟶ U.toScheme) (ha : a ≫ U.ι = q) (E' : U.toScheme.Modules) (E : W.Modules) :
    Nonempty ((Scheme.Modules.pullback a).obj E' ≅ E) ↔
      Nonempty ((Scheme.Modules.pullback (q ∣_ U)).obj E' ≅
        (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj E) := by
  have h1 : (q ⁻¹ᵁ U).ι ≫ a = q ∣_ U := by
    rw [← cancel_mono U.ι, Category.assoc, ha, morphismRestrict_ι]
  have hrange : Set.range (𝟙 W : W ⟶ W) ⊆ Set.range (q ⁻¹ᵁ U).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hw : U.ι (a w) ∈ Set.range U.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.comp_apply, ha] at hw
    exact hw
  let s : W ⟶ (q ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (q ⁻¹ᵁ U).ι (𝟙 W) hrange
  have hs : s ≫ (q ⁻¹ᵁ U).ι = 𝟙 W := IsOpenImmersion.lift_fac _ _ _
  have h2 : s ≫ q ∣_ U = a := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs,
      Category.id_comp, ha]
  constructor
  · rintro ⟨γ⟩
    exact ⟨GroundTheory.Heights₂.Heights.Model.pullbackCompIso h1 γ⟩
  · rintro ⟨δ⟩
    exact ⟨GroundTheory.Heights₂.Heights.Model.pullbackCompIso h2 δ ≪≫
      (GroundTheory.Heights₂.Heights.Model.pullbackCompIso hs (Iso.refl _)).symm ≪≫
        (Scheme.Modules.pullbackId W).app E⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
