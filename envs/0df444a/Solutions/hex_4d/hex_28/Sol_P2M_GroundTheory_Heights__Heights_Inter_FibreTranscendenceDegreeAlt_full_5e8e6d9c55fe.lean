-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_FibreTranscendenceDegreeAlt_full_5e8e6d9c55fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:37.173978+00:00
-- url     : https://prove2.me/submissions/b0c6bba5-4b7e-4440-9db2-44467ce06049

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_87.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Inter_EvalKerKrullDim_full_f667770b4ea2
import Theorems.hex_a9.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreTranscendenceDegreeAlt_proof_2aa7d8ec5771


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
namespace FibreTranscendenceDegreeAlt
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.FibreTranscendenceDegreeAlt.Statement :=
  GroundTheory.Heights₂.Heights.Inter.FibreTranscendenceDegreeAlt.proof GroundTheory.Heights₂.Heights.Inter.EvalKerKrullDim.full
end FibreTranscendenceDegreeAlt
end GroundTheory.Heights₂.Heights.Inter
