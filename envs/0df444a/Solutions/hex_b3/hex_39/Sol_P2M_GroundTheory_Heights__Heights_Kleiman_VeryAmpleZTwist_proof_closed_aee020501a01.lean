-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZTwist_proof_closed_aee020501a01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:42.601441+00:00
-- url     : https://prove2.me/submissions/7bbe8013-49d0-4794-8fc1-c251b3fad38f

import Mathlib
import Definitions.hex_ed.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZTwist
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Definitions.hex_e5.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVeryAmpleZTwistX
import Theorems.hex_67.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_proof_1c887bca4a14
import Theorems.hex_d3.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleTwistLocal_proof_820eda5b4c8e
import Theorems.hex_21.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175
import Theorems.hex_58.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZTwist_proof_28af41600539


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
universe u v w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace VeryAmpleZTwist
theorem _root_.solution : VeryAmpleZTwist.Statement.{u, v, w} :=
  VeryAmpleZTwist.proof VeryAmpleZFamily.proof
end VeryAmpleZTwist
end GroundTheory.Heights₂.Heights.Kleiman
