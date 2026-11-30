-- Prove2me | solution 1 for UpperTheory.idealSheaf_comap_eq_specIdealSheaf_of_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:37:20.133642+00:00
-- url     : https://prove2.me/submissions/6856b19b-a802-461d-8e02-e65800d93142

import Mathlib
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Definitions.hex_65.hex_46.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdealSheafComapEqSpecIdealSheafOfEqMap
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_6f.hex_f0.Thm_FunctorialResolution_Blowup_comap_specIdealSheaf_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup
private theorem sections_eq {S : Type} [CommRing S] {X : Scheme.{0}} (U : X.Opens) (hU : IsAffineOpen U)
    (φ : S →+* Γ(X, U)) (V : (U : Scheme.{0}).Opens) (e : V ≤ U.ι ⁻¹ᵁ U) :
    sectionsRingHom (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)) V =
      (U.ι.appLE U V e).hom.comp φ := by
  unfold sectionsRingHom
  change _ = (CommRingCat.ofHom φ ≫ U.ι.appLE U V e).hom
  congr 1
  have h2 : (Scheme.ΓSpecIso Γ(X, U)).inv ≫
      hU.isoSpec.hom.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) = U.ι.appLE U V e := by
    have h3 : hU.isoSpec.hom.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) =
        hU.isoSpec.hom.appTop ≫ (U : Scheme).presheaf.map (homOfLE le_top).op := rfl
    rw [h3, IsAffineOpen.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id_assoc, Scheme.Opens.ι_appLE,
      Scheme.Opens.topIso_inv]
    erw [← Functor.map_comp]
    rfl
  rw [Scheme.Hom.comp_appLE]
  calc _ = ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom φ))) ≫
        hU.isoSpec.hom.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) := rfl
    _ = _ := by
      rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
      exact congrArg (CommRingCat.ofHom φ ≫ ·) h2
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup
namespace UpperTheory
theorem _root_.solution :
    ∀ {S : Type} [CommRing S] {X : Scheme.{0}} (I : X.IdealSheafData) (N : X.affineOpens) (J : Ideal S)
        (φ : S →+* Γ(X, N.1)), I.ideal N = Ideal.map φ J →
        I.comap N.1.ι = (specIdealSheaf J).comap (N.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)) := by
  intro S _ X I N J φ h
  ext V : 1
  funext V
  have e : (V : (N.1 : Scheme.{0}).Opens) ≤ N.1.ι ⁻¹ᵁ N.1 := by
    intro x _
    exact x.2
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I N.1.ι N V e, h, Ideal.map_map,
    comap_specIdealSheaf_ideal, sections_eq N.1 N.2 φ V e]
end UpperTheory
