-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics__F_one_34abc0347d99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:44.693257+00:00
-- url     : https://prove2.me/submissions/01b0f8a4-c11d-4d73-ba63-6c8c7361409a

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_98.hex_a5.Thm_P2M_FrobeniusTiltOne_Bridge_RingBasics__F_one_e4ceeab537eb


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
theorem _root_.solution (x : Per.Fl p) : Per.σF (1 : Per.Gq p) x = x := by
  first | exact @FrobeniusTiltOne.Bridge.RingBasics.σF_one | exact FrobeniusTiltOne.Bridge.RingBasics.σF_one .. | (intros; apply FrobeniusTiltOne.Bridge.RingBasics.σF_one <;> assumption)
end GlobalTheory.RingBasics
