-- Prove2me | solution 1 for GlobalTheory.RingIface.bcris_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:12.702121+00:00
-- url     : https://prove2.me/submissions/c8ab5624-adb4-4988-9aeb-c2996b07eeeb

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_59.hex_bf.Thm_CrisHomExt_Bridge_CrisLoc_bcris_hom_ext
import Theorems.hex_e6.hex_9a.Thm_PeriodRingExt_Bridge_bcris_ext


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
theorem _root_.solution {R : Type} [CommRing R] {f g : Per.Bcris l →+* R}
    (h : ∀ x, f (algebraMap (Per.Acris l) (Per.Bcris l) x) = g (algebraMap (Per.Acris l) (Per.Bcris l) x)) : f = g := by
  first | exact @PeriodRingExt.Bridge.bcris_ext | exact PeriodRingExt.Bridge.bcris_ext .. | (intros; apply PeriodRingExt.Bridge.bcris_ext <;> assumption) | exact @CrisHomExt.Bridge.CrisLoc.bcris_hom_ext | exact CrisHomExt.Bridge.CrisLoc.bcris_hom_ext .. | (intros; apply CrisHomExt.Bridge.CrisLoc.bcris_hom_ext <;> assumption)
end GlobalTheory.RingIface
