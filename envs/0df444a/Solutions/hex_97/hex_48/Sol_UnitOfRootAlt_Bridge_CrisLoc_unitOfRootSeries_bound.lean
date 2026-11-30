-- Prove2me | solution 1 for UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:56.280304+00:00
-- url     : https://prove2.me/submissions/5e3dbf1d-5e7b-4952-aea6-19de177da73a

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
namespace UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
theorem _root_.solution {p v n k : ℕ} (hp : 2 ≤ p) (hv : p ^ v ≤ k + 1) (hk : p * (2 * n + 2) ≤ k) :
    p * (v + n) ≤ k := by
  rcases le_or_gt v (n + 2) with h | h
  · exact (Nat.mul_le_mul_left p (by omega)).trans hk
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
    have h1 : w + 1 ≤ p ^ w := Nat.lt_pow_self (by omega)
    have h2 : w + 2 + n + 1 ≤ p ^ w * p :=
      (by omega : w + 2 + n + 1 ≤ (w + 1) * 2).trans (Nat.mul_le_mul h1 hp)
    have h3 : p * (w + 2 + n + 1) ≤ p ^ (w + 2) := by
      rw [pow_succ, pow_succ, mul_comm]
      exact Nat.mul_le_mul_right p h2
    have h4 : p * (w + 2 + n + 1) = p * (w + 2 + n) + p := by ring
    omega
end UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
