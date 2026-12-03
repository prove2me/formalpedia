-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:21.386702+00:00
-- url     : https://prove2.me/submissions/65375a22-3ee4-4336-89f0-5ef560ea369d

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_9a.hex_71.Thm_P2M_ExtensionAlgebra_Bridge_RingBasics_awayMap_algebraMap__a1e7f1bd96bd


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
theorem _root_.solution (f : Per.Ainf p →+* Per.Ainf p) (x : Per.Ainf p) :
    Per.extP f (algebraMap (Per.Ainf p) (Per.AinfP p) x) = algebraMap (Per.Ainf p) (Per.AinfP p) (f x) := by
  first | exact @ExtensionAlgebra.Bridge.RingBasics.awayMap_algebraMap₂ | exact ExtensionAlgebra.Bridge.RingBasics.awayMap_algebraMap₂ .. | (intros; apply ExtensionAlgebra.Bridge.RingBasics.awayMap_algebraMap₂ <;> assumption)
end GlobalTheory.RingBasics
