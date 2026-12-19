-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackVanishingOfNullCycle_full_0b6770e8327c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:26.657728+00:00
-- url     : https://prove2.me/submissions/8504f68b-4977-4eaa-8a64-a51906019e03

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_31.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackEliminationOfVariable_full_1b543f771cd4
import Theorems.hex_b4.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackVanishingOfNullCycle_proof_aa8a5d6f65ec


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
namespace PullbackVanishingOfNullCycle
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.PullbackVanishingOfNullCycle.Statement :=
  GroundTheory.Heights₂.Heights.Inter.PullbackVanishingOfNullCycle.proof GroundTheory.Heights₂.Heights.Inter.PullbackEliminationOfVariable.full
end PullbackVanishingOfNullCycle
end GroundTheory.Heights₂.Heights.Inter
