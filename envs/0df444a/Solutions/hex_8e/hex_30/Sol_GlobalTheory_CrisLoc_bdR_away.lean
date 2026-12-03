-- Prove2me | solution 1 for GlobalTheory.CrisLoc.bdR_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:32:05.993493+00:00
-- url     : https://prove2.me/submissions/5193568a-4958-499d-bae1-45e802d66173

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_19.hex_43.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_LogQuot
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Theorems.hex_b9.hex_ab.Thm_DeRhamAway_Bridge_CrisLoc_bdR_away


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
open GlobalTheory GlobalTheory.CrisLoc
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CrisLoc
theorem _root_.solution (b : Per.AinfP l) (hb : Per.kerP l = Ideal.span {b}) :
    IsLocalization.Away (algebraMap (Per.AinfP l) (Per.BdRp l) b) (Per.BdR l) := by
  first | exact @DeRhamAway.Bridge.CrisLoc.bdR_away | exact DeRhamAway.Bridge.CrisLoc.bdR_away .. | (intros; apply DeRhamAway.Bridge.CrisLoc.bdR_away <;> assumption)
end GlobalTheory.CrisLoc
