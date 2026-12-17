-- Prove2me | solution 1 for GlobalTheory.RowReal.realLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:43.131481+00:00
-- url     : https://prove2.me/submissions/5781d61d-9d9f-42cb-b8c3-451af6b90fc6

import Mathlib
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRealPlacesDefinitePeriodsOnOneLineStatement
import Definitions.hex_62.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLine
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_d5.hex_4a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_big_mono
import Theorems.hex_4f.hex_b3.Thm_Formalism_MainNotions_RadialRules_big_mono
import Theorems.hex_5e.hex_13.Thm_GlobalTheory_RowReal_big_mono
import Theorems.hex_24.hex_06.Thm_GlobalTheory_RowReal_realLine_of_periodsOnLine
import Theorems.hex_21.hex_22.Thm_GlobalTheory_T_rowTest_realPlaces_definitePeriods_onOneLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RowReal
open GlobalTheory.RowClaim
namespace GlobalTheory.RowReal
theorem _root_.solution : Big fun ch => RealLine ch :=
  big_mono (fun ch h => realLine_of_periodsOnLine ch h) GlobalTheory.T.rowTest_realPlaces_definitePeriods_onOneLine
end GlobalTheory.RowReal
