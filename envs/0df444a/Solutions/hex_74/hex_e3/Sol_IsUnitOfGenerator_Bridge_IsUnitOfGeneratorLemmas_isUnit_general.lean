-- Prove2me | solution 1 for IsUnitOfGenerator.Bridge.IsUnitOfGeneratorLemmas.isUnit_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:23:39.020961+00:00
-- url     : https://prove2.me/submissions/d49be31a-6c9a-4bf6-b4f0-d2e963693035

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsUnitOfGenerator
open IsUnitOfGenerator.Bridge IsUnitOfGenerator.Bridge.IsUnitOfGeneratorLemmas
open Reformulated.AutPerF
namespace IsUnitOfGenerator.Bridge.IsUnitOfGeneratorLemmas
theorem _root_.solution {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
    [IsAlgClosed (FractionRing R)] {a : AinfInv p R} (h : AinfInv.kerTheta p R = Ideal.span {a}) :
    IsUnit (((algebraMap (BdRPlus p R) (BdR p R)).comp
      (algebraMap (AinfInv p R) (BdRPlus p R))) a) := by
  have h1 := congrArg (Ideal.map (algebraMap (AinfInv p R) (BdRPlus p R))) h
  have h2 : RingHom.ker (BdRPlus.theta p R) =
      Ideal.span {algebraMap (AinfInv p R) (BdRPlus p R) a} := by
    rw [BdRPlus.ker_theta_eq_map, h1, Ideal.map_span, Set.image_singleton]
  exact (BdR.algebraMap_ne_zero h2).isUnit
end IsUnitOfGenerator.Bridge.IsUnitOfGeneratorLemmas
