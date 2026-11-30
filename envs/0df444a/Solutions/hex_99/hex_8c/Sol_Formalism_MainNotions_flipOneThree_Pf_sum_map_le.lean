-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:20.639503+00:00
-- url     : https://prove2.me/submissions/7badc592-f109-4bc7-b204-fa5f78728498

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
open Classical
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {α β : Type*} (S : Finset α) (S' : Finset β) (φ : α → β) (hinj : Set.InjOn φ S)
    (hmap : ∀ x ∈ S, φ x ∈ S') (g : β → ℝ) (hg : ∀ y ∈ S', 0 ≤ g y) :
    ∑ x ∈ S, g (φ x) ≤ ∑ y ∈ S', g y := by
  calc ∑ x ∈ S, g (φ x) = ∑ y ∈ S.image φ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ S', g y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmap) (fun y hy _ => hg y hy)
end Formalism.MainNotions.flipOneThree.Pf
