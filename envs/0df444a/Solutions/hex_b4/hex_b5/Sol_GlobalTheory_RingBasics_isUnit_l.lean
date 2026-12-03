-- Prove2me | solution 1 for GlobalTheory.RingBasics.isUnit_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:36:14.750365+00:00
-- url     : https://prove2.me/submissions/58fa8967-a854-4d69-8e77-dbf9796001e4

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.RingBasics
theorem _root_.solution : IsUnit ((l : ℕ) : Per.AinfP l) := by
  first | exact @PrimeIsUnit.Bridge.RingBasics.isUnit_l | exact PrimeIsUnit.Bridge.RingBasics.isUnit_l .. | (intros; apply PrimeIsUnit.Bridge.RingBasics.isUnit_l <;> assumption)
end GlobalTheory.RingBasics
