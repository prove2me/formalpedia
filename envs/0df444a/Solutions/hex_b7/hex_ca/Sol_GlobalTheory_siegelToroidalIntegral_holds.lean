-- Prove2me | solution 1 for GlobalTheory.siegelToroidalIntegral_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:41:31.086019+00:00
-- url     : https://prove2.me/submissions/15a58296-59d3-48e1-bec7-376c5a98805b

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_4d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsForFanStatement
import Definitions.hex_3a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedChartsStatement
import Definitions.hex_8d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalIntegralHolds
import Theorems.hex_ff.hex_da.Thm_GlobalTheory_T_siegelIntegralToroidal_of_polarisedChartsForFan
import Theorems.hex_b8.hex_13.Thm_GlobalTheory_T_siegelToroidalCompactification_polarisedCharts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.SiegelToroidalIntegral :=
  GlobalTheory.T.siegelIntegralToroidal_of_polarisedChartsForFan GlobalTheory.T.siegelToroidalCompactification_polarisedCharts
end GlobalTheory
