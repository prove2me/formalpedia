-- Prove2me | solution 1 for GlobalTheory.Points.isClosedEmbedding_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:11.915234+00:00
-- url     : https://prove2.me/submissions/e306c9c3-8f9c-4ee2-b504-c9074b35b177

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_28.hex_22.Thm_GlobalTheory_Points_isEmbedding_comp_of_isClosedImmersion
import Theorems.hex_c6.hex_a1.Thm_GlobalTheory_Points_mem_range_comp_iff_of_isClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.Points
theorem _root_.solution [T1Space C] (i : X ⟶ Y) [IsClosedImmersion i] :
    IsClosedEmbedding fun x : Sp C ⟶ X => x ≫ i := by
  refine ⟨isEmbedding_comp_of_isClosedImmersion i, ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_le y (le_preimage_top _)
  have hy' := mt (mem_range_comp_iff_of_isClosedImmersion i hV y hyV).2 hy
  push Not at hy'
  obtain ⟨f, hf, hne⟩ := hy'
  filter_upwards [(isOpen_basicSet V f (isOpen_compl_singleton (x := (0 : C)))).mem_nhds ⟨hyV, hne⟩]
    with z hz hz' using hz.2 ((mem_range_comp_iff_of_isClosedImmersion i hV z hz.1).1 hz' f hf)
end GlobalTheory.Points
