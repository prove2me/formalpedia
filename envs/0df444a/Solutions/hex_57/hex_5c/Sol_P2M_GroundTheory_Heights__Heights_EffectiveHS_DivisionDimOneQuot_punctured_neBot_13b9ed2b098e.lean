-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:47.651933+00:00
-- url     : https://prove2.me/submissions/53c6bd18-8113-4add-be9d-ebb00c0d5c10

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution (A : FinHolAtlas 1 U) (x : U) : (𝓝[≠] x).NeBot := by
  rw [neBot_iff]
  intro h
  have hx : x ∈ (A.chart (chartIdx A x)).source := Classical.choose_spec (A.cover x)
  have ho : IsOpen ({x} : Set U) := (isOpen_singleton_iff_punctured_nhds x).2 h
  have := (A.chart (chartIdx A x)).isOpen_image_of_subset_source ho
    (Set.singleton_subset_iff.2 hx)
  rw [Set.image_singleton] at this
  exact not_isOpen_singleton _ this
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
