-- Prove2me | solution 1 for UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.succ_mul_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:40.047237+00:00
-- url     : https://prove2.me/submissions/90cb9f12-4476-4dd9-92ef-58ec8ed94fbb

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_88.hex_d0.Thm_Reformulated_AutPerF_AcrisZero_factorial_mul_gamma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootAlt
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open UnitOfRootAlt.Bridge UnitOfRootAlt.Bridge.CrisLoc UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) (k : ℕ) :
    ((k + 1 : ℕ) : Acris p R) * term u hu k =
      algebraMap (Ainf p R) (Acris p R) (u - 1) ^ (k + 1) := by
  rw [term, ← map_natCast (algebraMap (AcrisZero p R) (Acris p R)), ← map_mul, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.factorial_succ, AcrisZero.factorial_mul_gamma, map_pow,
    ← IsScalarTower.algebraMap_apply]
end UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
