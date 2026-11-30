-- Prove2me | solution 1 for GlobalTheory.exists_isCompact_open_preimage_eq_of_isInducing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:50:08.683572+00:00
-- url     : https://prove2.me/submissions/ce74b67d-61d6-4852-95d8-4d7fc28e2794

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PrespectralSpace Y] {f : X → Y} (hf : Topology.IsInducing f) {U : Set X} (hU : IsOpen U) (hc : IsCompact U) :
    ∃ V : Set Y, IsOpen V ∧ IsCompact V ∧ f ⁻¹' V = U := by
  obtain ⟨W, hW, rfl⟩ := hf.isOpen_iff.1 hU
  obtain ⟨V, hVc, hVo, h1, h2⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (hc.image hf.continuous) hW (Set.image_preimage_subset _ _)
  exact ⟨V, hVo, hVc, Set.Subset.antisymm (Set.preimage_mono h2) (Set.image_subset_iff.1 h1)⟩
end GlobalTheory
