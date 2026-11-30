-- Prove2me | solution 1 for SheetDecomposition.Cov.val_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:16:22.823796+00:00
-- url     : https://prove2.me/submissions/57993c69-c5a1-43bc-aa8f-c8aa21e0a15a

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_0d.hex_5e.Thm_SheetDecomposition_Cov_centre_eq
import Theorems.hex_7e.hex_b5.Thm_SheetDecomposition_Cov_val_pull
import Theorems.hex_89.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_RegAtRing_exists_div
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b4.hex_17.Thm_P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_41.Thm_SheetDecomposition_CovSch_val_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}
namespace SheetDecomposition.Cov
theorem _root_.solution (hξ : IsCptGen ξ) (hall : ∀ q : X, genPt ξ ⤳ q) (hn : IsNormalScheme X)
    (hdom : ξ ≫ f = spMap fn ≫ ξ₀) (U : Y.Opens) (h₀ : centre ξ₀ ∈ U) (θ : Ω) (P : Γ(Y, U)[X]) (hP : P.Monic)
    (hθ : eval₂ (fn.comp (val ξ₀ U h₀)) θ P = 0) (z : Sp ℂ ⟶ X) (hz : centre (z ≫ f) ∈ U) :
    ∃ θ₀ : ℂ, ∀ G : Γ(Y, U)[X], ValAt ξ z (eval₂ (fn.comp (val ξ₀ U h₀)) θ G) (eval₂ (val (z ≫ f) U hz) θ₀ G) := by
  let q : Cpt ξ := ⟨centre z, hall _⟩
  have hq : centre z ∈ f ⁻¹ᵁ U := hz
  have hg : centre ξ ∈ f ⁻¹ᵁ U := by
    have : centre (ξ ≫ f) ∈ U := by rw [centre_eq hdom]; exact h₀
    exact this
  let ρ : Γ(Y, U) →+* X.presheaf.stalk (centre z) :=
    (X.presheaf.germ (f ⁻¹ᵁ U) (centre z) hq).hom.comp (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom
  let j : X.presheaf.stalk (centre z) →+* Ω := genMap ξ q
  let e : X.presheaf.stalk (centre z) →+* ℂ := (Scheme.stalkClosedPointTo z).hom
  have h1 : j.comp ρ = fn.comp (val ξ₀ U h₀) := RingHom.ext fun r =>
    (genMap_germ' q _ hq hg _).trans (val_pull hdom U h₀ _ le_rfl hg r)
  have h2 : e.comp ρ = val (z ≫ f) U hz := RingHom.ext fun r => val_comp z f U _ le_rfl hq hz r
  obtain ⟨τ, hτ⟩ : ∃ τ, j τ = θ := by
    have := (hn (centre z)).1
    have := (hn (centre z)).2
    let _ : Algebra (X.presheaf.stalk (centre z)) Ω := j.toAlgebra
    have : FaithfulSMul (X.presheaf.stalk (centre z)) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (hξ.inj q)
    have : IsFractionRing (X.presheaf.stalk (centre z)) Ω := IsFractionRing.of_field _ _ fun x => by
      obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, h⟩ := RegAtRing.exists_div hξ q x
      exact ⟨a, b, h⟩
    refine IsIntegrallyClosed.isIntegral_iff.1 ⟨P.map ρ, hP.map ρ, ?_⟩
    rw [eval₂_map]
    exact (congrArg (fun φ => eval₂ φ θ P) h1).trans hθ
  refine ⟨e τ, fun G => ⟨hall _, eval₂ ρ τ G, ?_, ?_⟩⟩
  · show j _ = _
    rw [hom_eval₂, h1, hτ]
  · show e _ = _
    rw [hom_eval₂, h2]
end SheetDecomposition.Cov
