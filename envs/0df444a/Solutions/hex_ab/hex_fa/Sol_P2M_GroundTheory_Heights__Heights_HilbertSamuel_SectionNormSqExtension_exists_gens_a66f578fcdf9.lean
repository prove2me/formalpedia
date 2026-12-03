-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_gens_a66f578fcdf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:42.173279+00:00
-- url     : https://prove2.me/submissions/22228ce5-5ee2-4e6e-b31d-d7347d0efc50

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Theorems.hex_b2.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_homog_comp_62edac984d94
import Theorems.hex_33.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_sum_comp_7cddf5c774b4
import Theorems.hex_2e.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_mem_eec92c6db4f3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (y : (Σ k, ι k) → Ω) :
    ∃ F : Finset (MRing ι × (K → ℕ)), (∀ p ∈ F, IsMultiHomog p.1 p.2 ∧ p.1 ∈ mCoordIdeal y) ∧
      mCoordIdeal y ≤ Ideal.span ((fun p => p.1) '' (F : Set (MRing ι × (K → ℕ)))) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (mCoordIdeal y) : (mCoordIdeal y).FG)
  refine ⟨s.biUnion fun g => (g.support.image _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension.blockDeg).image fun δ => (comp g δ, δ), ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hg, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨homog_comp g δ, comp_mem ?_ δ⟩
    rw [← hs]
    exact Submodule.subset_span hg
  · rw [← hs]
    refine Submodule.span_le.mpr fun g hg => ?_
    rw [← sum_comp g]
    refine Ideal.sum_mem _ fun δ hδ => Ideal.subset_span ⟨(comp g δ, δ), ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hδ⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
