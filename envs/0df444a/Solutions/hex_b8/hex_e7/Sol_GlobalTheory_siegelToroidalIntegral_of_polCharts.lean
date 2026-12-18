-- Prove2me | solution 1 for GlobalTheory.siegelToroidalIntegral_of_polCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:55:55.853882+00:00
-- url     : https://prove2.me/submissions/68c9efa5-8064-4a89-ae01-4b7098200051

import Mathlib
import Definitions.hex_d3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsStatement
import Definitions.hex_4c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantSmoothProjFanNoSelfIntersectionsStatement
import Definitions.hex_7f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsForFan
import Theorems.hex_c0.hex_98.Thm_GlobalTheory_T_exists_invariant_smoothProjFan_noSelfIntersections
import Theorems.hex_c3.hex_84.Thm_GlobalTheory_T_siegelIntegralToroidal_of_polarisedCharts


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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.SiegelToroidalPolCharts → GlobalTheory.Published.SiegelToroidalIntegral :=
  GlobalTheory.T.siegelIntegralToroidal_of_polarisedCharts GlobalTheory.T.exists_invariant_smoothProjFan_noSelfIntersections
end GlobalTheory
