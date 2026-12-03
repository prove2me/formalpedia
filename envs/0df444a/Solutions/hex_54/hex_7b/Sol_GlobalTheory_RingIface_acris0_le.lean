-- Prove2me | solution 1 for GlobalTheory.RingIface.acris0_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:31:40.932032+00:00
-- url     : https://prove2.me/submissions/ef28e9e8-72ba-4b6e-a03a-254e2f8c8da8

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_49.hex_04.Thm_GlobalTheory_RingIface_Acris0_le_of_dividedPowers
import Theorems.hex_56.hex_f8.Thm_CrisZeroDividedPowersLe_Bridge_Acris0_le_of_dividedPowers
import Theorems.hex_61.hex_c7.Thm_CrisZeroLeAlt_Bridge_acris0_le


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (S : Subalgebra (Formalism.Per.Ainf l) (Formalism.Per.AinfP l)), (∀ x : Formalism.Per.Ainf l, Formalism.Per.θ l x = 0 → ∀ (n : ℕ) (y : Formalism.Per.AinfP l), ((n.factorial : ℕ) : Formalism.Per.AinfP l) * y = algebraMap (Formalism.Per.Ainf l) (Formalism.Per.AinfP l) x ^ n → y ∈ S) → Formalism.Per.Acris0 l ≤ S := by
  first | exact @CrisZeroLeAlt.Bridge.acris0_le | exact CrisZeroLeAlt.Bridge.acris0_le .. | (intros; apply CrisZeroLeAlt.Bridge.acris0_le <;> assumption) | exact @CrisZeroDividedPowersLe.Bridge.Acris0_le_of_dividedPowers | exact CrisZeroDividedPowersLe.Bridge.Acris0_le_of_dividedPowers .. | (intros; apply CrisZeroDividedPowersLe.Bridge.Acris0_le_of_dividedPowers <;> assumption)
end GlobalTheory.RingIface
