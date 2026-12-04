-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PoincareLelongAlt_proof_caf6fb4d3a0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:24.791463+00:00
-- url     : https://prove2.me/submissions/32f2ec3e-3b8d-41fc-bdb4-8d9390247e5e

import Mathlib
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_e8.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPush
import Definitions.hex_9f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTail
import Theorems.hex_d6.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_poincareLelong_of_hironaka
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge
import Theorems.hex_28.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resDivPush_of
import Theorems.hex_99.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists_of_hironaka


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.Inter
namespace PoincareLelongAlt
theorem _root_.solution (hRes : ReciprocityTheory.AnForm.R.FinalTheorems.GFLogStC ∧ ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE)
    (hInt : PtsIntegrableStatement) (hSide : DivPushResSideStatement)
    (hPt : DivPushPointStatement) : ArithmeticPoincareLelongFormula :=
  poincareLelong_of_hironaka hRes (resDivPush_of (resExists_of_hironaka hRes) resBridge hInt hSide hPt)
end PoincareLelongAlt
end GroundTheory.Heights₂.Heights.Inter
