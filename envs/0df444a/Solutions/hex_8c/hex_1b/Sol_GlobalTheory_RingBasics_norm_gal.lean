-- Prove2me | solution 1 for GlobalTheory.RingBasics.norm_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:36:14.454153+00:00
-- url     : https://prove2.me/submissions/afadcda5-0c70-4dc7-b9e4-4f0675960da3

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_3c.hex_75.Thm_GaloisNormAlt_Bridge_RingBasics_norm_gal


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
theorem _root_.solution (g : Per.Gq p) (x : Per.Qb p) : ‖g x‖ = ‖x‖ := by
  first | exact @GaloisNormAlt.Bridge.RingBasics.norm_gal | exact GaloisNormAlt.Bridge.RingBasics.norm_gal .. | (intros; apply GaloisNormAlt.Bridge.RingBasics.norm_gal <;> assumption)
end GlobalTheory.RingBasics
