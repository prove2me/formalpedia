-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagRatioBasis_full_f450dbb40b2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:48:02.553741+00:00
-- url     : https://prove2.me/submissions/91bead26-9718-436f-8747-6860f1f32c01

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_8d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_YYRatioBasis_full_1e7f7dc53366
import Theorems.hex_74.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRatioBasis_proof_f83996677b7d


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
namespace DiagRatioBasis
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagRatioBasis.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagRatioBasis.proof GroundTheory.Heights₂.Heights.Inter.YYRatioBasis.full
end DiagRatioBasis
end GroundTheory.Heights₂.Heights.Inter
