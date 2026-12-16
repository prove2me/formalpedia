-- Prove2me | solution 1 for GlobalTheory.T.deep_existence_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:34:47.473177+00:00
-- url     : https://prove2.me/submissions/907bbed9-4f75-4756-803f-70575a5eefd0

import Mathlib
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepExistenceStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepExistenceStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_06.hex_3d.Thm_GlobalTheory_CovTop_DeepExist_deepEx
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → DeepEx := by
  first | exact @GlobalTheory.CovTop.DeepExist.deepEx | exact GlobalTheory.CovTop.DeepExist.deepEx | (intros; apply GlobalTheory.CovTop.DeepExist.deepEx <;> assumption)
end _root_.GlobalTheory.T
