-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_YYRatioBasis_full_1e7f7dc53366
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:49.91268+00:00
-- url     : https://prove2.me/submissions/2e0d3add-30f5-4daf-921b-d6192851ad13

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_53.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Inter_MobiusAlgIndep_full_b1bd9b65648b
import Theorems.hex_f3.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Inter_YYRatioBasis_proof_629de21163cc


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
namespace YYRatioBasis
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.YYRatioBasis.Statement :=
  GroundTheory.Heights₂.Heights.Inter.YYRatioBasis.proof GroundTheory.Heights₂.Heights.Inter.MobiusAlgIndep.full
end YYRatioBasis
end GroundTheory.Heights₂.Heights.Inter
