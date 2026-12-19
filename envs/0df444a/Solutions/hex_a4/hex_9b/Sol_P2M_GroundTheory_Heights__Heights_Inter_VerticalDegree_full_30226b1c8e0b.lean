-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_VerticalDegree_full_30226b1c8e0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:50:48.868533+00:00
-- url     : https://prove2.me/submissions/9606c671-f7fa-4269-9531-294d2e551f70

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_39.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreDimensionZero_full_d527d3ead368
import Theorems.hex_a7.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartRankAdjoin_full_e10db125e365
import Theorems.hex_56.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Inter_VerticalDegreeAfterAdjoining_full_0c210c84585b
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_VerticalDegree_proof_8544e4bdb78b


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
namespace GroundTheory.Heights₂.Heights.Inter
namespace VerticalDegree
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.VerticalDegree.Statement :=
  GroundTheory.Heights₂.Heights.Inter.VerticalDegree.proof GroundTheory.Heights₂.Heights.Inter.FibreDimensionZero.full GroundTheory.Heights₂.Heights.Inter.ChartRankAdjoin.full GroundTheory.Heights₂.Heights.Inter.VerticalDegreeAfterAdjoining.full
end VerticalDegree
end GroundTheory.Heights₂.Heights.Inter
