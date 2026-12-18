-- Prove2me | solution 1 for GlobalTheory.T.exists_fanOrder_ideal_thetaCompactification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:52:08.968507+00:00
-- url     : https://prove2.me/submissions/e3548ec6-f094-40c7-b1ba-506a1fca38c6

import Mathlib
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactification
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactificationStatement
import Theorems.hex_89.hex_7e.Thm_GlobalTheory_Poinc_idealSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : IdealSt := by
  first | exact @GlobalTheory.Poinc.idealSt_holds | exact GlobalTheory.Poinc.idealSt_holds | (intros; apply GlobalTheory.Poinc.idealSt_holds <;> assumption)
end _root_.GlobalTheory.T
