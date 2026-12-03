-- Prove2me | solution 1 for GlobalTheory.RingIface.alg_mem_FilD_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:31:32.637068+00:00
-- url     : https://prove2.me/submissions/a2e9f7ea-a103-4d2f-b6ad-f8057923885f

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_6a.hex_13.Thm_GlobalTheory_RingIface_alg_mem_FilD_nat
import Theorems.hex_51.hex_36.Thm_DeRhamFiltrationNat_Bridge_alg_mem_FilD_nat
import Theorems.hex_39.hex_31.Thm_DeRhamFiltrationZero_Bridge_alg_mem_FilD_zero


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (y : Formalism.Per.BdRp l), algebraMap (Formalism.Per.BdRp l) (Formalism.Per.BdR l) y ∈ Formalism.Per.FilD l 0 := by
  first | exact @DeRhamFiltrationZero.Bridge.alg_mem_FilD_zero | exact DeRhamFiltrationZero.Bridge.alg_mem_FilD_zero .. | (intros; apply DeRhamFiltrationZero.Bridge.alg_mem_FilD_zero <;> assumption) | exact @DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat | exact DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat .. | (intros; apply DeRhamFiltrationNat.Bridge.alg_mem_FilD_nat <;> assumption)
end GlobalTheory.RingIface
