-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:31:32.664575+00:00
-- url     : https://prove2.me/submissions/7d2595cd-fc8f-4472-aa1a-6c16a2e239f3

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_34.hex_66.Thm_P2M_UntiltFrobenius_Bridge_RingBasics_untilt__F_07f434e6601c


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
theorem _root_.solution (g : Per.Gq p) (x : Per.Fl p) : (Per.σF g x).untilt = Per.σO g x.untilt := by
  first | exact @UntiltFrobenius.Bridge.RingBasics.untilt_σF | exact UntiltFrobenius.Bridge.RingBasics.untilt_σF .. | (intros; apply UntiltFrobenius.Bridge.RingBasics.untilt_σF <;> assumption)
end GlobalTheory.RingBasics
