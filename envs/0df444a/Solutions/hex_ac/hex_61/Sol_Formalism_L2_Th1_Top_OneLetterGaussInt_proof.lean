-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OneLetterGaussInt_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:29:48.538478+00:00
-- url     : https://prove2.me/submissions/38888909-f58f-4a74-b777-a1a2d7e10cac

import Definitions.hex_5e.hex_f4.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementA
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_89.hex_ae.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryIntProof
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_26.hex_65.Thm_Formalism_L2_Th1_D_oneLetterGaussFinal
import Theorems.hex_00.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_cm2
import Theorems.hex_5d.hex_b8.Thm_ReciprocityTheory_ChartRestriction_L1_cm3
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.Th1.Top
theorem _root_.solution : OneLetterGaussInt := Formalism.L2.Th1.D.oneLetterGaussFinal cm2 cm3 cm4
end Formalism.L2.Th1.Top
