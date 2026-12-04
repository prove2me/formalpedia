-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:45:39.688095+00:00
-- url     : https://prove2.me/submissions/5fd8394f-251b-4628-afb2-2bb0280d2c42

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_08.hex_83.Thm_CrystallineSemistableComparison_Pb_Site_pt_hom
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution (𝒱 : Set X.Opens) (T : Thick (nlFun γ p X q κ)) (h : InU (sSup 𝒱) T) :
    ∃ (m : ℕ) (s : Fin m → T.B ⧸ T.J), Ideal.span (Set.range s) = ⊤ ∧
      ∀ k, ∃ V ∈ 𝒱, ∀ (T' : Thick (nlFun γ p X q κ)) (ψ : T ⟶ T'),
        IsUnit (Ideal.quotientMap T'.J ψ.φ ψ.hle (s k)) → InU V T' := by
  classical
  have hcov : ∀ x : PrimeSpectrum (T.B ⧸ T.J), ∃ V ∈ 𝒱, ∃ g : T.B ⧸ T.J, x ∈ PrimeSpectrum.basicOpen g ∧
      ∀ z : PrimeSpectrum (T.B ⧸ T.J), z ∈ PrimeSpectrum.basicOpen g → z ∈ (pt T ⁻¹ᵁ V : (Spec (CommRingCat.of (T.B ⧸ T.J))).Opens) := by
    intro x
    have hx : x ∈ (pt T ⁻¹ᵁ (sSup 𝒱) : (Spec (CommRingCat.of (T.B ⧸ T.J))).Opens) :=
      h (show x ∈ (⊤ : (Spec (CommRingCat.of (T.B ⧸ T.J))).Opens) from trivial)
    have hx' : (pt T) x ∈ sSup 𝒱 := hx
    obtain ⟨V, hV, hxV⟩ := TopologicalSpace.Opens.mem_sSup.1 hx'
    let U : TopologicalSpace.Opens (PrimeSpectrum (T.B ⧸ T.J)) := pt T ⁻¹ᵁ V
    obtain ⟨v, ⟨g, rfl⟩, hxv, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ (U : Set (PrimeSpectrum (T.B ⧸ T.J))) from hxV) U.isOpen
    exact ⟨V, hV, g, hxv, fun z hz => hsub hz⟩
  choose V hV g hxg hsub using hcov
  have htop : Ideal.span (Set.range g) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    refine top_le_iff.1 fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxg x⟩
  obtain ⟨s', hs', hspan⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  refine ⟨s'.card, fun k => (s'.equivFin.symm k : T.B ⧸ T.J), ?_, fun k => ?_⟩
  · have : Set.range (fun k => (s'.equivFin.symm k : T.B ⧸ T.J)) = (s' : Set (T.B ⧸ T.J)) := by
      ext e
      constructor
      · rintro ⟨k, rfl⟩
        exact (s'.equivFin.symm k).2
      · intro he
        exact ⟨s'.equivFin ⟨e, he⟩, by simp⟩
    rw [this, hspan]
  obtain ⟨x, hx⟩ := hs' (s'.equivFin.symm k).2
  refine ⟨V x, hV x, fun T' ψ hu z _ => ?_⟩
  rw [pt_hom ψ]
  refine hsub x (Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J ψ.φ ψ.hle)) z) ?_
  rw [hx]
  change _ ∉ _
  intro hmem
  have : Ideal.quotientMap T'.J ψ.φ ψ.hle (s'.equivFin.symm k : T.B ⧸ T.J) ∈ z.asIdeal := hmem
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ this hu)
end GlobalTheory.CompanionTheory.ZarCosieve
