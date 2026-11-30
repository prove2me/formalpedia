-- Prove2me | solution 1 for GlobalTheory.Points.isEmbedding_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:27:11.123135+00:00
-- url     : https://prove2.me/submissions/d23a9b13-e043-4a77-8f79-0b05cc35603a

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_Points_isOpenEmbedding_comp
import Theorems.hex_28.hex_22.Thm_GlobalTheory_Points_isEmbedding_comp_of_isClosedImmersion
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
theorem _root_.solution (i : X ⟶ Y) [IsImmersion i] : IsEmbedding fun x : Sp C ⟶ X => x ≫ i := by
  have h := (isOpenEmbedding_comp (C := C) i.coborderRange.ι).isEmbedding.comp
    (isEmbedding_comp_of_isClosedImmersion i.liftCoborder)
  convert h using 1
  ext1 x
  simp only [Function.comp_apply, Category.assoc, Scheme.Hom.liftCoborder_ι]
end GlobalTheory.Points
