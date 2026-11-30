-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Known.metricChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:26.717228+00:00
-- url     : https://prove2.me/submissions/0c83d130-5490-4ad1-86c9-a6d71dcdbd60

import Mathlib
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_60.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageArithClosed
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Theorems.hex_67.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_metricChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Known
open ReciprocityTheory.ChartRestriction.G
namespace GlobalTheory.CompanionTheory.Ar.PB.Known
theorem _root_.solution : AI.I2.MetricChangeStatement := Geo.metricChange
end GlobalTheory.CompanionTheory.Ar.PB.Known
