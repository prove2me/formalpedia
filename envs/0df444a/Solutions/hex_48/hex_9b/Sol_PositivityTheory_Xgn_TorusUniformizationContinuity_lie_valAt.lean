-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationContinuity.lie_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:49.154255+00:00
-- url     : https://prove2.me/submissions/a099856e-4c8b-4c40-8b21-ec1e931a6e56

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_d8.hex_a9.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_spMap_cmp
import Theorems.hex_d0.hex_d3.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_ringHom_eq
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spMap_dual_comp
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
namespace PositivityTheory.Xgn.TorusUniformizationContinuity
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} (hall : ∀ q : X, genPt ξ ⤳ q)
    {G : Over X} [GrpObj G] [IsCommMonObj G] {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li)
    {R : Type} [CommRing R] (x : Sp R ⟶ X) [IsOpenImmersion x] {E : Type} [AddCommGroup E] [Module R E]
    (MR : LieModel G x E) (ψ : R →+* Ω) (hψ : spMap ψ ≫ x = ξ) (e : E) (f : Li)
    (hf : (M.pt f).left = spMap (dualMap ψ) ≫ (MR.pt e).left) (z : Sp ℂ ⟶ X) (g : R →+* ℂ)
    (hg : spMap g ≫ x = z) (v : epsAt z ⟶ G) (hv : v.left = spMap (dualMap g) ≫ (MR.pt e).left) :
    M.ValAt z f v := by
  have hq : (X.fromSpecStalk (centre z)) (IsLocalRing.closedPoint (X.presheaf.stalk (centre z))) ∈ x.opensRange := by
    rw [Scheme.fromSpecStalk_closedPoint, ← hg]
    exact ⟨spMap g (IsLocalRing.closedPoint ℂ), rfl⟩
  obtain ⟨κ, hκ⟩ := exists_lift (A := X.presheaf.stalk (centre z)) x (X.fromSpecStalk (centre z)) hq
  obtain ⟨Fq, _, _, ⟨Mq⟩⟩ := lieModel_exists X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z))
  obtain ⟨β, hβ⟩ := exists_tr (B := X.presheaf.stalk (centre z)) x (X.fromSpecStalk (centre z)) κ hκ MR Mq
  have h1 : (genMap ξ ⟨centre z, hall _⟩).comp κ = ψ := by
    refine ringHom_eq x ?_
    rw [← spMap_cmp, Category.assoc, hκ, hψ]
    exact LieTangent.spec_genMap ξ ⟨centre z, hall _⟩
  have h2 : (Scheme.stalkClosedPointTo z).hom.comp κ = g := by
    refine ringHom_eq x ?_
    rw [← spMap_cmp, Category.assoc, hκ, hg]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  refine ⟨hall _, Mq.pt (β e), ⟨Mq.tan _, ?_⟩, ?_⟩
  · rw [hf, ← h1, ← spMap_dual_comp, Category.assoc, ← hβ]
  · rw [hv, ← h2, ← spMap_dual_comp, Category.assoc, ← hβ]
end PositivityTheory.Xgn.TorusUniformizationContinuity
