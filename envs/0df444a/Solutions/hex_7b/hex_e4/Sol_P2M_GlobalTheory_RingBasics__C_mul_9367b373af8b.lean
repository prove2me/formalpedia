-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics__C_mul_9367b373af8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:34:58.039607+00:00
-- url     : https://prove2.me/submissions/9a54f91d-2673-400d-8547-415b6f39a749

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d5.hex_ed.Thm_P2M_FrobeniusMulComplex_Bridge_RingBasics__C_mul_4ba57f474127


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
theorem _root_.solution (g h : Per.Gq p) (x : ℂ_[p]) : Per.σC (g * h) x = Per.σC g (Per.σC h x) := by
  first | exact @FrobeniusMulComplex.Bridge.RingBasics.σC_mul | exact FrobeniusMulComplex.Bridge.RingBasics.σC_mul .. | (intros; apply FrobeniusMulComplex.Bridge.RingBasics.σC_mul <;> assumption)
end GlobalTheory.RingBasics
