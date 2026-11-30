-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.isClosedEmbedding_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:49.176688+00:00
-- url     : https://prove2.me/submissions/51bc2e26-b518-4811-a97a-8b2175202233

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Points_PtsOver_isEmbedding_map
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_Points_PtsOver_range_map
import Theorems.hex_9e.hex_3b.Thm_GlobalTheory_Points_isClosedEmbedding_comp
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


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
namespace PtsOver
theorem _root_.solution [T1Space C] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} (i : X ⟶ Y)
    [IsClosedImmersion i] (hi : i ≫ q = p) (s : Sp C ⟶ S) : IsClosedEmbedding (PtsOver.map i hi s) :=
  ⟨PtsOver.isEmbedding_map i hi s (isClosedEmbedding_comp i).isEmbedding, by
    rw [PtsOver.range_map]
    exact (isClosedEmbedding_comp i).isClosed_range.preimage continuous_subtype_val⟩
end PtsOver
end GlobalTheory.Points
