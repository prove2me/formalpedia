-- Prove2me | solution 1 for LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.theta_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:49.079831+00:00
-- url     : https://prove2.me/submissions/90ab00cc-9deb-46ba-af53-9cc94a607b83

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LogOfPartial
open LogOfPartial.Bridge LogOfPartial.Bridge.CrisIncl LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
open Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
namespace LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    BdRPlus.theta p R (algebraMap (Ainf p R) (BdRPlus p R) u) = 1 := by
  rw [BdRPlus.theta_algebraMap_ainf, hu, map_one]
end LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
