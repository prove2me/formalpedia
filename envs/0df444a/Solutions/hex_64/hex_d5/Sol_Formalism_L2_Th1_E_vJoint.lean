-- Prove2me | solution 1 for Formalism.L2.Th1.E.vJoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:10.01613+00:00
-- url     : https://prove2.me/submissions/9d5ad316-0e53-4b66-8ed5-b4ca03069a09

import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_5b.hex_33.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ThetaFromPhiDerivative
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Theorems.hex_8c.hex_99.Thm_Formalism_L2_Th1_E_joint_integrality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
namespace Formalism.L2.Th1.E
theorem _root_.solution : VJoint := joint_integrality
end Formalism.L2.Th1.E
