-- Prove2me | solution 1 for GlobalTheory.RingBasics.exists_pow_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:31:35.870145+00:00
-- url     : https://prove2.me/submissions/f0ed7cad-7f50-4ef1-a67c-703814b1bdea

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_dc.hex_67.Thm_PowDivFactorialAlt_Bridge_RingBasics_exists_pow_div_factorial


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
theorem _root_.solution (n : ℕ) :
    ∃ c : ℤ_[l], ((n.factorial : ℕ) : ℤ_[l]) * c = ((l : ℕ) : ℤ_[l]) ^ n := by
  first | exact @PowDivFactorialAlt.Bridge.RingBasics.exists_pow_div_factorial | exact PowDivFactorialAlt.Bridge.RingBasics.exists_pow_div_factorial .. | (intros; apply PowDivFactorialAlt.Bridge.RingBasics.exists_pow_div_factorial <;> assumption)
end GlobalTheory.RingBasics
