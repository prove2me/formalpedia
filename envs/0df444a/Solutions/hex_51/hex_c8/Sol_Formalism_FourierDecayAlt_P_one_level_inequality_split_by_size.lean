-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.one_level_inequality_split_by_size
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:09:57.178277+00:00
-- url     : https://prove2.me/submissions/7b69ee42-6064-44df-a624-4664c25ad6d7

import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_b1.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveSemidefinitePullback
import Definitions.hex_22.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockStartPoints
import Definitions.hex_5b.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormDomination
import Definitions.hex_4b.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinitePointSets
import Definitions.hex_24.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelCoefficients
import Definitions.hex_2f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AntidiagMulDiagonal
import Definitions.hex_7e.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequalitySplitBySize
import Theorems.hex_54.hex_43.Thm_Formalism_FourierDecayAlt_P_diagStep
import Theorems.hex_39.hex_fb.Thm_Formalism_FourierDecayAlt_P_levelInequalityOfSteps
import Theorems.hex_e0.hex_4f.Thm_Formalism_FourierDecayAlt_P_longBlockStep
import Theorems.hex_95.hex_39.Thm_Formalism_FourierDecayAlt_P_schurRecursion_true
import Theorems.hex_ee.hex_97.Thm_Formalism_FourierDecayAlt_P_singleBlockStep
import Theorems.hex_39.hex_6a.Thm_Formalism_FourierDecayAlt_P_splitByLastSize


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
theorem _root_.solution : Formalism.FourierDecayAlt.TB.OneLevel :=
  levelInequalityOfSteps splitByLastSize schurRecursion_true diagStep
    singleBlockStep longBlockStep
end Formalism.FourierDecayAlt.P
