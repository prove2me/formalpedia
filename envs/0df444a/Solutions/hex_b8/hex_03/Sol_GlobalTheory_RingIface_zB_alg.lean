-- Prove2me | solution 1 for GlobalTheory.RingIface.zB_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:31:43.865805+00:00
-- url     : https://prove2.me/submissions/b4320327-213a-49c0-94a2-a9c40824afef

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_RingIface_zB_eq_aB_zA
import Theorems.hex_3c.hex_61.Thm_CrisGeneratorAlgebra_Bridge_zB_alg
import Theorems.hex_34.hex_9b.Thm_GeneratorRelation_Bridge_zB_eq_aB_zA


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (z : ℤ_[l]), Formalism.Per.zB l z = algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.Acris l) (Formalism.Per.zA l z)) := by
  first | exact @CrisGeneratorAlgebra.Bridge.zB_alg | exact CrisGeneratorAlgebra.Bridge.zB_alg .. | (intros; apply CrisGeneratorAlgebra.Bridge.zB_alg <;> assumption) | exact @GeneratorRelation.Bridge.zB_eq_aB_zA | exact GeneratorRelation.Bridge.zB_eq_aB_zA .. | (intros; apply GeneratorRelation.Bridge.zB_eq_aB_zA <;> assumption)
end GlobalTheory.RingIface
