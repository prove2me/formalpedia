-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_WWRatioBasis_full_dda4d82e2b30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:54.041806+00:00
-- url     : https://prove2.me/submissions/89c4f502-09bd-45a9-a028-c9ac40d3f12b

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_53.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Inter_MobiusAlgIndep_full_b1bd9b65648b
import Theorems.hex_03.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Inter_WWRatioBasis_proof_5b4ea3f75b4d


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
namespace WWRatioBasis
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.WWRatioBasis.Statement :=
  GroundTheory.Heights₂.Heights.Inter.WWRatioBasis.proof GroundTheory.Heights₂.Heights.Inter.MobiusAlgIndep.full
end WWRatioBasis
end GroundTheory.Heights₂.Heights.Inter
