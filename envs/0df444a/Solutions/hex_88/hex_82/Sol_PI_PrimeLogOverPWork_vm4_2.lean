-- Prove2me | solution 2 for PI.PrimeLogOverPWork.vm4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:24.626739+00:00
-- url     : https://prove2.me/submissions/029962b6-7608-4217-b080-83dc231895de

import Definitions.hex_93.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MertensLogSum_LogFactorialEqSumLog
import Definitions.hex_4f.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MertensLogSum_PrimeLogOverPWork
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PrimeLogOverPWork
open Finset ArithmeticFunction Nat
theorem solution : Λ 4 = Real.log 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
