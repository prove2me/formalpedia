-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_IntClosureLocFinite_full_f5e5cc95228a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:47.179327+00:00
-- url     : https://prove2.me/submissions/fe4c23ac-aad9-46cd-8aad-d577029327d9

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_7f.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Inter_RelAlgClosureFinite_full_7b1ca969bdc8
import Theorems.hex_66.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Inter_IntClosureLocFinite_proof_b41b36e97dba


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
namespace IntClosureLocFinite
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.IntClosureLocFinite.Statement :=
  GroundTheory.Heights₂.Heights.Inter.IntClosureLocFinite.proof GroundTheory.Heights₂.Heights.Inter.RelAlgClosureFinite.full
end IntClosureLocFinite
end GroundTheory.Heights₂.Heights.Inter
