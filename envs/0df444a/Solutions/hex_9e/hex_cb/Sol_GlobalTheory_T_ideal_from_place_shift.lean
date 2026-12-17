-- Prove2me | solution 1 for GlobalTheory.T.ideal_from_place_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:40.978792+00:00
-- url     : https://prove2.me/submissions/076f82cb-f0e6-4477-8db3-d0e59c6a8812

import Mathlib
import Definitions.hex_1e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealFromPlaceShift
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_c7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealFromPlaceShiftStatement
import Theorems.hex_ed.hex_d4.Thm_GlobalTheory_CMIdeal_idealSt_of_placeShiftSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PlaceShiftSt → IdealSt := by
  first | exact @GlobalTheory.CMIdeal.idealSt_of_placeShiftSt | exact GlobalTheory.CMIdeal.idealSt_of_placeShiftSt | (intros; apply GlobalTheory.CMIdeal.idealSt_of_placeShiftSt <;> assumption)
end _root_.GlobalTheory.T
