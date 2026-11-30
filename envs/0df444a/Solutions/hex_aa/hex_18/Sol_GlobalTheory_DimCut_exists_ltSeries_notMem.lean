-- Prove2me | solution 1 for GlobalTheory.DimCut.exists_ltSeries_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:35:14.046512+00:00
-- url     : https://prove2.me/submissions/9b788d5d-6cc7-42de-9034-6c4b873e0c16

import Mathlib
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Theorems.hex_f6.hex_59.Thm_GlobalTheory_DimCut_exists_ltSeries_of_anti
import Theorems.hex_6d.hex_bc.Thm_GlobalTheory_DimCut_le_iff_specializes
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.DimCut
variable {X : Scheme.{0}}
namespace GlobalTheory.DimCut
theorem _root_.solution [IsLocallyNoetherian X] (p : LTSeries X) (hp : p.length ≠ 0) {D V : X.Opens}
    (g : Γ(X, V)) (hg : D ⊓ V = X.basicOpen g) (hV : p.head ∈ V) (hD : p.head ∉ D) :
    ∃ q : LTSeries X, q.length + 1 = p.length ∧ q.last ≤ p.last ∧ q.last ∉ D := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hV V.isOpen
  have hUV' : U ≤ V := hUV
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let g' : Γ(X, U) := X.presheaf.map (homOfLE hUV').op g
  have hg' : X.basicOpen g' = D ⊓ U := by
    rw [Scheme.basicOpen_res, ← hg, inf_comm D V, ← inf_assoc, inf_eq_left.2 hUV', inf_comm]
  let φ : PrimeSpectrum Γ(X, U) → X := fun a => hU.fromSpec a
  have hr : ∀ x, x ∈ U ↔ ∃ a, φ a = x := fun x => by
    change x ∈ (U : Set X) ↔ _
    rw [← hU.range_fromSpec]; rfl
  have hm : ∀ a, φ a ∈ D ↔ g' ∉ a.asIdeal := fun a => by
    have h₁ : φ a ∈ X.basicOpen g' ↔ g' ∉ a.asIdeal := by
      change a ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g' ↔ _
      rw [hU.fromSpec_preimage_basicOpen]; rfl
    rw [← h₁, hg']
    exact ⟨fun h => ⟨h, (hr _).2 ⟨a, rfl⟩⟩, fun h => h.1⟩
  have hφ : ∀ a b, φ b ≤ φ a ↔ a ≤ b := fun a b =>
    ((@Scheme.Hom.isOpenEmbedding _ _ _ hU.isOpenImmersion_fromSpec).isInducing.specializes_iff (x := a) (y := b)).trans
      (PrimeSpectrum.le_iff_specializes a b).symm
  choose P hP using fun i => (hr (p i)).1 ((le_iff_specializes.1 (p.head_le i)).mem_open U.isOpen hxU)
  obtain ⟨q, a, h₁, h₂, h₃, h₄⟩ := exists_ltSeries_of_anti φ hφ p P hP g'
    (by by_contra h; exact hD ((show φ (P 0) = p.head from hP 0) ▸ (hm _).2 h)) hp
  exact ⟨q, h₁, h₃, fun h => (hm a).1 (h₂ ▸ h) h₄⟩
end GlobalTheory.DimCut
