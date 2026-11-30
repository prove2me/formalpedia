-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_avoid_c1942a388252
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:14:57.20009+00:00
-- url     : https://prove2.me/submissions/081ec0fa-758c-4b66-96ca-9e7bf30961ee

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_38.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_Avoid
import Theorems.hex_e4.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_exists_form_avoid_7ec45983efdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.AI.I2.AvoidStatement := by
  intro R _ K _ ι _ Ws hWs
  exact GroundTheory.Heights₂.Heights.Inter.AvoidRing.exists_form_avoid (↑Ws : Set (Ideal (MRingOver R ι)))
    Ws.finite_toSet (fun W hW => hWs W (Finset.mem_coe.mp hW))
end GroundTheory.Heights₂.Heights.ForSecondHalf
