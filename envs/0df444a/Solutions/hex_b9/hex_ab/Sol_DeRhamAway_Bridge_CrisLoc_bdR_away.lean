-- Prove2me | solution 1 for DeRhamAway.Bridge.CrisLoc.bdR_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:23:46.834569+00:00
-- url     : https://prove2.me/submissions/09696a7f-995d-4678-93a7-7f3a974721e7

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_86.hex_63.Thm_Reformulated_AutPerF_BdR_isLocalization_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeRhamAway
namespace DeRhamAway
namespace Bridge.CrisLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (b : (Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l))) (hb : (Reformulated.AutPerF.AinfInv.kerTheta l ↥(PadicComplexInt l)) = Ideal.span {b}), IsLocalization.Away (algebraMap ((Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) b) ((Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) := by
  intro l _ b hb
  refine Reformulated.AutPerF.BdR.isLocalization_away ?_
  have h := congrArg (Ideal.map (algebraMap (Reformulated.AutPerF.AinfInv l ↥(PadicComplexInt l))
    (Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l)))) hb
  rw [Reformulated.AutPerF.BdRPlus.ker_theta_eq_map, h, Ideal.map_span, Set.image_singleton]
end Bridge.CrisLoc
end DeRhamAway
