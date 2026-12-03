-- Prove2me | solution 1 for GlobalTheory.RingBasics.norm_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:31:56.273163+00:00
-- url     : https://prove2.me/submissions/aa9d2764-0016-4d7c-bbeb-7b5a9e73095d

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_84.hex_63.Thm_NormEqValuation_Bridge_RingBasics_norm_eq_val
import Theorems.hex_ce.hex_1d.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_norm_eq_val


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
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.RingBasics
theorem _root_.solution (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  first | exact @NormEqValuation.Bridge.RingBasics.norm_eq_val | exact NormEqValuation.Bridge.RingBasics.norm_eq_val .. | (intros; apply NormEqValuation.Bridge.RingBasics.norm_eq_val <;> assumption)
end GlobalTheory.RingBasics
