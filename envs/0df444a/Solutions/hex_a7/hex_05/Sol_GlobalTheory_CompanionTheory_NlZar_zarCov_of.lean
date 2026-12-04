-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.zarCov_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:47:46.52351+00:00
-- url     : https://prove2.me/submissions/0f6aea22-0524-4925-bb0b-0eca24deb979

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_14.hex_1e.Thm_GlobalTheory_CompanionTheory_NlZar_exists_cover
import Theorems.hex_08.hex_31.Thm_GlobalTheory_CompanionTheory_NlZar_locN_univ
import Theorems.hex_bf.hex_eb.Thm_GlobalTheory_CompanionTheory_NlZar_span_lift
import Theorems.hex_b7.hex_86.Thm_GlobalTheory_CompanionTheory_NlZar_pt_hom
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_68.hex_54.Thm_GlobalTheory_CompanionTheory_ThickPt_inU_map
import Theorems.hex_6e.hex_74.Thm_GlobalTheory_CompanionTheory_ThickZar_span_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution {Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))} (𝒱 𝒲 : Set X.Opens) (hc : ∀ W ∈ 𝒲, W ≤ sSup 𝒱)
    (hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), St Q₀ 𝒲 T → St Q₀ 𝒲 (locN T a))
    (F : (St Q₀ 𝒲).FullSubcategory ⥤ ModuleCat.{0} R)
    (hF : ∀ (T' : (St Q₀ 𝒲).FullSubcategory) {m : ℕ} (f : Fin m → T'.obj.B), Ideal.span (Set.range f) = ⊤ →
      Nonempty (CrystallineSemistableComparison.B.LocMod F T' (fun S => locO hl T' (∏ k ∈ S, f k)) (fun S => locOHom hl T' (∏ k ∈ S, f k)))) :
    CrystallineSemistableComparison.B.ZarCov F (fun T => St Q₀ 𝒱 T.obj) := by
  refine ⟨fun T T' φ hT => ?_, fun T => ?_⟩
  · obtain ⟨-, V, hV, hU⟩ := hT
    exact ⟨T'.property.1, V, hV, GlobalTheory.CompanionTheory.ThickPt.inU_map V φ.hom hU⟩
  obtain ⟨-, W, hW, hTW⟩ := T.property
  have hpt : ∀ x, ∃ V ∈ 𝒱, pt T.obj x ∈ V := fun x => by
    have h1 : pt T.obj x ∈ W := hTW (show x ∈ (⊤ : (Spec (CommRingCat.of (T.obj.B ⧸ T.obj.J))).Opens) from trivial)
    exact (TopologicalSpace.Opens.mem_sSup).1 (hc W hW h1)
  obtain ⟨m, s, hs, hcov⟩ := exists_cover (pt T.obj) 𝒱 hpt
  choose f hf using fun k => Ideal.Quotient.mk_surjective (s k)
  have hspan : Ideal.span (Set.range f) = ⊤ := span_lift T.obj f s hf hs
  refine ⟨m, fun k _ ψ => IsUnit (ψ.hom.φ (f k)), fun k T₁ T₂ ψ χ h => h.map χ.hom.φ, fun k T₁ ψ h => ?_, fun T' φ => ?_⟩
  · obtain ⟨V, hV, hVk⟩ := hcov k
    refine ⟨T₁.property.1, V, hV, ?_⟩
    have hu : IsUnit (Ideal.quotientMap T₁.obj.J ψ.hom.φ ψ.hom.hle (s k)) := by
      rw [← hf k]; exact h.map (Ideal.Quotient.mk T₁.obj.J)
    have h2 := hVk _ _ hu
    unfold InU
    rw [pt_hom ψ.hom]
    exact h2
  have hg : Ideal.span (Set.range fun k => φ.hom.φ (f k)) = ⊤ := by
    have h := congrArg (Ideal.map φ.hom.φ) hspan
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  obtain ⟨hM⟩ := hF T' (fun k => φ.hom.φ (f k)) hg
  refine ⟨fun S => locO hl T' (∏ k ∈ S, φ.hom.φ (f k)), fun S => locOHom hl T' _, fun S k hk => ?_, fun S T'' ψ h => ?_, ⟨hM⟩⟩
  · exact GlobalTheory.CompanionTheory.ThickZar.unit_of_mem (F := CrystallineSemistableComparison.B.schFn q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) T'.obj
      (fun k => φ.hom.φ (f k)) S hk
  · have hu : IsUnit (ψ.hom.φ (∏ k ∈ S, φ.hom.φ (f k))) := by
      rw [map_prod]
      exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one h
    obtain ⟨χ, hχ, hχu⟩ := locN_univ T'.obj _ ψ.hom hu
    refine ⟨ObjectProperty.homMk χ, ObjectProperty.hom_ext _ hχ, fun χ' h' => ObjectProperty.hom_ext _ (hχu χ'.hom ?_)⟩
    exact congrArg (fun t => t.hom) h'
end GlobalTheory.CompanionTheory.NlZar
