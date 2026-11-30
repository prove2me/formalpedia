-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:26.751172+00:00
-- url     : https://prove2.me/submissions/c632b1c2-21ad-469f-866a-269bb84fa18e

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Theorems.hex_2c.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
set_option linter.unusedSectionVars false
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {ρ : Y → X} (h : HoloMap B A ρ) {V : Set X}
    {g : X → ℂ} (hg : A.HoloOn V g) : B.HoloOn (ρ ⁻¹' V) fun y => g (ρ y) :=
  holo_comp hg (fun _ hy => hy) (fun _ _ => h.1.continuousAt) fun y _ j k hj hk =>
    h.2 j k _ ⟨(B.chart j).map_source hj, by rwa [mem_preimage, (B.chart j).left_inv hj]⟩
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
