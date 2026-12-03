-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics_ker___57e69c1ed634
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:44.613996+00:00
-- url     : https://prove2.me/submissions/2350eda2-f68a-4fa8-ba53-023b0af6e09a

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_16.hex_91.Thm_P2M_FrobeniusKernel_Bridge_RingBasics_ker___3736530ab42f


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
theorem _root_.solution (g : Per.Gq p) : Per.kerP p ≤ Ideal.comap (Per.extP (Per.σA g)) (Per.kerP p) := by
  first | exact @FrobeniusKernel.Bridge.RingBasics.ker_σ | exact FrobeniusKernel.Bridge.RingBasics.ker_σ .. | (intros; apply FrobeniusKernel.Bridge.RingBasics.ker_σ <;> assumption)
end GlobalTheory.RingBasics
