-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.sharp_recursion_theorem_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T16:54:02.661327+00:00
-- url     : https://prove2.me/submissions/63666b38-bbed-400e-a5f4-a352d6ff7f15

import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_b1.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveSemidefinitePullback
import Definitions.hex_22.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockStartPoints
import Definitions.hex_5b.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormDomination
import Definitions.hex_4b.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinitePointSets
import Definitions.hex_24.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelCoefficients
import Definitions.hex_2f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AntidiagMulDiagonal
import Definitions.hex_7e.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequalitySplitBySize
import Theorems.hex_51.hex_c8.Thm_Formalism_FourierDecayAlt_P_one_level_inequality_split_by_size
import Theorems.hex_db.hex_39.Thm_Formalism_FourierDecayAlt_P_limitStep
import Theorems.hex_99.hex_26.Thm_Formalism_FourierDecayAlt_P_towerBoundOfSteps
import Theorems.hex_a5.hex_92.Thm_P2M_Formalism_FourierDecayAlt_P_joint_theorem_A__e6b3bc7ee1c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.TB.TheoremA :=
  towerBoundOfSteps one_level_inequality_split_by_size limitStep joint_theorem_A'
end Formalism.FourierDecayAlt.P
