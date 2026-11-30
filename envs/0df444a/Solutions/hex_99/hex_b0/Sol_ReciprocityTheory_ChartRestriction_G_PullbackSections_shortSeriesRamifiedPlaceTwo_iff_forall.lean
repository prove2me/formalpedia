-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.shortSeriesRamifiedPlaceTwo_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:52:11.088289+00:00
-- url     : https://prove2.me/submissions/6c9732cf-93a2-466e-b19e-1b1118bf5c65

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : ShortSeriesRamifiedPlaceTwo ↔ ∀ D, ShortSeriesRamifiedPlaceTwoAt D := by
  first
    | exact Iff.rfl
    | exact ⟨fun h D => h D, fun h D => h D⟩
    | exact ⟨fun h D T hF j hj w g hg la y hla => h D T hF j hj w g hg la y hla,
        fun h D T hF j hj w g hg la y hla => h D T hF j hj w g hg la y hla⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
