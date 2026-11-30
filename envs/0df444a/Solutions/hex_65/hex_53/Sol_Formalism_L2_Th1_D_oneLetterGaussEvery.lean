-- Prove2me | solution 1 for Formalism.L2.Th1.D.oneLetterGaussEvery
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:59:57.230911+00:00
-- url     : https://prove2.me/submissions/27c4e441-e1dc-4993-8966-d81375b20dfc

import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_86.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussEveryOf
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Theorems.hex_31.hex_2e.Thm_Formalism_L2_Th1_D_nrcmOfCM4
import Theorems.hex_8f.hex_f7.Thm_Formalism_L2_Th1_D_OneLetterGaussEvery_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
namespace Formalism.L2.Th1.D
theorem _root_.solution : OneLetterGaussEvery := OneLetterGaussEvery_of nrcmOfCM4
end Formalism.L2.Th1.D
