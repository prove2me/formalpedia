-- Prove2me | solution 1 for GlobalTheory.T.sum_constant_of_deep_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:30.996401+00:00
-- url     : https://prove2.me/submissions/75dc8ceb-0c44-402b-8977-7aa76f20f846

import Mathlib
import Definitions.hex_b1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumConstantOfDeepGood
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumConstantOfDeepGoodStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_75.hex_80.Thm_GlobalTheory_CovTop_sumC_of_deepGood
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
theorem _root_.solution : DeepGood → SumC := by
  first | exact @GlobalTheory.CovTop.sumC_of_deepGood | exact GlobalTheory.CovTop.sumC_of_deepGood | (intros; apply GlobalTheory.CovTop.sumC_of_deepGood <;> assumption)
end _root_.GlobalTheory.T
