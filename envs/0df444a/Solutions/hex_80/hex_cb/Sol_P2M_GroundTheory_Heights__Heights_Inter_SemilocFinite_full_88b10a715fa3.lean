-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocFinite_full_88b10a715fa3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:50:49.687628+00:00
-- url     : https://prove2.me/submissions/c85fb3c4-05b4-4991-aed0-e7fab1f6f878

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocIntegral_full_832e54fa6071
import Theorems.hex_bf.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingIntClosureFinite_full_c5542bd11982
import Theorems.hex_2f.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingDimOne_full_3b30dc992fe3
import Theorems.hex_a0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocFinite_proof_4d6e0aea541a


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
namespace SemilocFinite
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.SemilocFinite.Statement :=
  GroundTheory.Heights₂.Heights.Inter.SemilocFinite.proof GroundTheory.Heights₂.Heights.Inter.SemilocIntegral.full GroundTheory.Heights₂.Heights.Inter.LocRingIntClosureFinite.full GroundTheory.Heights₂.Heights.Inter.LocRingDimOne.full
end SemilocFinite
end GroundTheory.Heights₂.Heights.Inter
