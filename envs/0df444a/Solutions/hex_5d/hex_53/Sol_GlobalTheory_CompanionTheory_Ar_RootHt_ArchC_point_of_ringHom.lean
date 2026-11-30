-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.point_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:50:43.303244+00:00
-- url     : https://prove2.me/submissions/f1fbdc7f-1b37-4bb4-be20-ac2dcbc2b4c9

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_1a.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_germ_closedPoint
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {F : Type} [Field F]
    (g : Γ(X, U) →+* F) :
    ∃ h : centre (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) ∈ U, ∀ t : Γ(X, U),
      (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X)).hom
        (X.presheaf.germ U _ h t) = g t := by
  have h0 : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have hc : centre (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) ∈ U :=
    h0 (Set.mem_univ (Spec.map (CommRingCat.ofHom g) (IsLocalRing.closedPoint F)))
  refine ⟨hc, fun t => ?_⟩
  have h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) ⁻¹ᵁ U :=
    fun z _ => h0 (Set.mem_univ (Spec.map (CommRingCat.ofHom g) z))
  have h1 : hU.fromSpec.appLE U ⊤ h0 = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact Category.comp_id _
  have h2 : (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X).appLE U ⊤ h' =
      hU.fromSpec.appLE U ⊤ h0 ≫ (Spec.map (CommRingCat.ofHom g)).appTop :=
    (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom g)) hU.fromSpec U ⊤ ⊤ h0 le_rfl).symm
  have h3 : X.presheaf.germ U _ hc ≫ Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) =
      (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of F)).hom :=
    germ_closedPoint (R := .of F) _ U hc
  have h4 : X.presheaf.germ U _ hc ≫ Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec : Sp F ⟶ X) =
      CommRingCat.ofHom g := by
    rw [h3, h2, h1, Category.assoc, Scheme.ΓSpecIso_naturality]
    exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso Γ(X, U)) _
  exact congrArg (fun q => q.hom t) h4
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
