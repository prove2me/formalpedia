-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.nr_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:09:51.197856+00:00
-- url     : https://prove2.me/submissions/57420d70-b67b-4936-b7e0-a3ec166acb2c

import Definitions.hex_33.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PSmooth
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {U : Set V} {A : Γ →* (V →L[ℝ] V)} {φ : V → ℝ} (H : Hyp U A φ) {h : V}
    (hh : h ∈ U) : ∃ γ, Nr U A φ h γ := by
  by_contra hne
  have hz : ∀ γ, φ (A γ⁻¹ h) = 0 := fun γ => by
    by_contra h0
    exact hne ⟨γ, H.mapsTo _ h hh, subset_closure h0⟩
  have hs := H.sum_one h hh
  simp only [hz, finsum_zero] at hs
  exact zero_ne_one hs
end PositivityTheory.KB.WhittakerCocycle
