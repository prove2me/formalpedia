-- Prove2me | solution 1 for GlobalTheory.T.recursion_of_gram_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:07.129548+00:00
-- url     : https://prove2.me/submissions/8f0ab35a-e026-4432-b4ed-73b459124bf0

import Mathlib
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RecursionOfGramBound
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RecursionOfGramBoundStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1c.hex_41.Thm_GlobalTheory_CovTop_rec_of_gram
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
theorem _root_.solution : Gram → Rec := by
  first | exact @GlobalTheory.CovTop.rec_of_gram | exact GlobalTheory.CovTop.rec_of_gram | (intros; apply GlobalTheory.CovTop.rec_of_gram <;> assumption)
end _root_.GlobalTheory.T
