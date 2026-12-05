-- Prove2me | solution 1 for GlobalTheory.T.two_le_rootDiscriminant_and_split_arithmetic_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:39.374521+00:00
-- url     : https://prove2.me/submissions/5027ce1d-faa2-4d4e-9537-b7c7721470f5

import Mathlib
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticCondition
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_57.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticConditionStatement
import Theorems.hex_f3.hex_d3.Thm_GlobalTheory_two_le_rdE_and_arithmeticConditionsS0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, 2 ≤ D.host.rdE ∧ ArithmeticConditionsOfDatum D := by
  first | exact @GlobalTheory.two_le_rdE_and_arithmeticConditionsS0 | exact GlobalTheory.two_le_rdE_and_arithmeticConditionsS0 | (intros; apply GlobalTheory.two_le_rdE_and_arithmeticConditionsS0 <;> assumption)
