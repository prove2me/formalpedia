-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isCompatChart_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:18:13.128906+00:00
-- url     : https://prove2.me/submissions/c5fd7041-3a35-43ac-ae77-8cff55370f2e

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel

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
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution (A : FinHolAtlas e X) (k : Fin A.n) : IsCompatChart A (A.chart k) :=
  fun j => ⟨A.holo j k, A.holo k j⟩
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
