-- Prove2me | solution 1 for Formalism.L2.Th1.Top.ThmAEntryEveryInt_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:29:58.666608+00:00
-- url     : https://prove2.me/submissions/c963e266-e0a4-44ac-9ba2-526a86dfad39

import Definitions.hex_5e.hex_f4.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementA
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_89.hex_ae.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryIntProof
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_a5.hex_a9.Thm_Formalism_L2_Th1_D_thmAEntryEvery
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
namespace Formalism.L2.Th1.Top
theorem _root_.solution : ThmAEntryEveryInt := Formalism.L2.Th1.D.thmAEntryEvery cm4
end Formalism.L2.Th1.Top
