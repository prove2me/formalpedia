-- Prove2me | solution 1 for GlobalTheory.RingIface.sigD_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:03.42117+00:00
-- url     : https://prove2.me/submissions/8153ecb8-a315-4072-979a-ab2604a2ae4c

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_e9.hex_46.Thm_DeRhamSigmaAlgebra_Bridge_sigD_alg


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
theorem _root_.solution (g : Per.Gq l) (b : Per.BdRp l) : Per.σD g (algebraMap (Per.BdRp l) (Per.BdR l) b) =
    algebraMap (Per.BdRp l) (Per.BdR l) (Per.σDp g b) := by
  first | exact @DeRhamSigmaAlgebra.Bridge.sigD_alg | exact DeRhamSigmaAlgebra.Bridge.sigD_alg .. | (intros; apply DeRhamSigmaAlgebra.Bridge.sigD_alg <;> assumption)
end GlobalTheory.RingIface
