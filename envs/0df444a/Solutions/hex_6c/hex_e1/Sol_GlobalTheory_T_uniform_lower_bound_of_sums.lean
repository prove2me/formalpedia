-- Prove2me | solution 1 for GlobalTheory.T.uniform_lower_bound_of_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:30:33.815981+00:00
-- url     : https://prove2.me/submissions/bb78699d-3b25-4278-9fd7-85a67ebd8c18

import Mathlib
import Definitions.hex_01.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformLowerBoundOfSums
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformLowerBoundOfSumsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d7.hex_7a.Thm_GlobalTheory_CovTop_FromComp_uLow_of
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
theorem _root_.solution : DeepGood → Size → Deg → Share → Height → HS → SumC → ULow := by
  first | exact @GlobalTheory.CovTop.FromComp.uLow_of | exact GlobalTheory.CovTop.FromComp.uLow_of | (intros; apply GlobalTheory.CovTop.FromComp.uLow_of <;> assumption)
end _root_.GlobalTheory.T
