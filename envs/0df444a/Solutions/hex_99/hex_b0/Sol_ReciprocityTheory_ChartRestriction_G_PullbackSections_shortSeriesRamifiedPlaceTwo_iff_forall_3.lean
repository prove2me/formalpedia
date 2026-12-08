-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.PullbackSections.shortSeriesRamifiedPlaceTwo_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:12:36.154482+00:00
-- url     : https://prove2.me/submissions/d04a9141-2699-41ab-a0cc-2ddee253bf86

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
theorem solution : ShortSeriesRamifiedPlaceTwo ↔ ∀ D, ShortSeriesRamifiedPlaceTwoAt D := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ShortSeriesRamifiedPlaceTwo; try unfold ShortSeriesRamifiedPlaceTwoAt; first | tauto | simp_all | grind | aesop)
