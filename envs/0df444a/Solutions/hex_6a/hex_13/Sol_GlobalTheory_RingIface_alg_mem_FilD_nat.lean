-- Prove2me | solution 1 for GlobalTheory.RingIface.alg_mem_FilD_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:36:22.882404+00:00
-- url     : https://prove2.me/submissions/110fe1c6-c521-4d56-93c6-5de89d0dbad6

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_51.hex_36.Thm_DeRhamFiltrationNat_Bridge_alg_mem_FilD_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingIface
open Formalism Reformulated.AutPerF
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.RingIface
theorem _root_.solution {n : ℕ} {z : Per.BdRp l} (h : z ∈ Per.FilP l n) :
    algebraMap (Per.BdRp l) (Per.BdR l) z ∈ Per.FilD l (n : ℤ) := by
  first | exact @DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat | exact DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat .. | (intros; apply DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat <;> assumption)
end GlobalTheory.RingIface
