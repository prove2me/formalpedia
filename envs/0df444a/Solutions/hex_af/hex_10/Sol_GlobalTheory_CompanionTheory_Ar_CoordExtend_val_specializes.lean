-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.val_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:49:37.44279+00:00
-- url     : https://prove2.me/submissions/f059902b-91c2-4469-a3e6-3c8e0317fbef

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Theorems.hex_91.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_spec_germ_fromSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (τ : CommRingCat.of R ⟶ CommRingCat.of S) (f : Spec (CommRingCat.of R) ⟶ X)
    (w : centre (Spec.map τ ≫ f) ⤳ centre f) (s : X.presheaf.stalk (centre f)) :
    val (Spec.map τ ≫ f) ((X.presheaf.stalkSpecializes w).hom s) = τ.hom (val f s) := by
  obtain ⟨W, hW, g, rfl⟩ := X.presheaf.germ_exist s
  obtain ⟨_, ⟨U, hU, rfl⟩, hmem, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hW W.2
  replace hU : IsAffineOpen U := hU
  have hUW : U ≤ W := hle
  have hmem' : centre (Spec.map τ ≫ f) ∈ U := w.mem_open U.2 hmem
  have h1 := spec_germ_fromSpec f hU hmem
  have h2 := spec_germ_fromSpec (Spec.map τ ≫ f) hU hmem'
  have h3 : X.presheaf.germ U _ hmem' ≫ valC (Spec.map τ ≫ f) =
      (X.presheaf.germ U _ hmem ≫ valC f) ≫ τ := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, h2, Spec.map_comp, Category.assoc, h1]
  have h5 : X.presheaf.germ U _ hmem ≫ X.presheaf.stalkSpecializes w = X.presheaf.germ U _ hmem' :=
    TopCat.Presheaf.germ_stalkSpecializes ..
  rw [← h5, Category.assoc] at h3
  have h6 : X.presheaf.map (homOfLE hUW).op ≫ X.presheaf.germ U _ hmem = X.presheaf.germ W _ hW :=
    X.presheaf.germ_res (homOfLE hUW) _ hmem
  rw [← h6]
  exact congrArg (fun q => q.hom ((X.presheaf.map (homOfLE hUW).op).hom g)) h3
end GlobalTheory.CompanionTheory.Ar.CoordExtend
