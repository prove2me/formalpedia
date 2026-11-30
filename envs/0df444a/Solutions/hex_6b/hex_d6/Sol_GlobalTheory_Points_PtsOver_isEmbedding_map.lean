-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.isEmbedding_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:35.585124+00:00
-- url     : https://prove2.me/submissions/adf978ad-012e-4b0d-ae1f-131638df031d

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion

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
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} (g : X ⟶ Y) (hg : g ≫ q = p)
    (s : Sp C ⟶ S) (H : IsEmbedding fun x : Sp C ⟶ X => x ≫ g) : IsEmbedding (PtsOver.map g hg s) :=
  IsEmbedding.of_comp (PtsOver.continuous_map g hg s) continuous_subtype_val
    (H.comp IsEmbedding.subtypeVal)
end PtsOver
end GlobalTheory.Points
