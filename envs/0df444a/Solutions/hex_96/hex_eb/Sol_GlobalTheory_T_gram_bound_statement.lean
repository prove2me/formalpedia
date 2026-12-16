-- Prove2me | solution 1 for GlobalTheory.T.gram_bound_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:09:33.571039+00:00
-- url     : https://prove2.me/submissions/12de158b-6c58-4a39-b2a8-1db17ae3c142

import Mathlib
import Definitions.hex_24.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramBoundStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramBoundStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_10.Thm_GlobalTheory_CovTop_gram_of_hypotheses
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
theorem _root_.solution : Hypotheses2 → Gram := by
  first | exact @GlobalTheory.CovTop.gram_of_hypotheses | exact GlobalTheory.CovTop.gram_of_hypotheses | (intros; apply GlobalTheory.CovTop.gram_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
