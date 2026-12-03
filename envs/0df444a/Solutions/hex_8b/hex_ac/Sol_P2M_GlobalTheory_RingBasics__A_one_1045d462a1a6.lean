-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics__A_one_1045d462a1a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:35.751629+00:00
-- url     : https://prove2.me/submissions/f3bd6962-6c25-43e7-b4c1-3e62680768ca

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_95.hex_d6.Thm_P2M_FrobeniusOneA_Bridge_RingBasics__A_one_be8529a531d9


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
theorem _root_.solution (x : Per.Ainf p) : Per.σA (1 : Per.Gq p) x = x := by
  first | exact @FrobeniusOneA.Bridge.RingBasics.σA_one | exact FrobeniusOneA.Bridge.RingBasics.σA_one .. | (intros; apply FrobeniusOneA.Bridge.RingBasics.σA_one <;> assumption)
end GlobalTheory.RingBasics
