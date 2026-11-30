-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.exists_pow_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:43.794996+00:00
-- url     : https://prove2.me/submissions/5c1420cf-9dde-4d3b-bb1a-b48651feeb4d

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
import Theorems.hex_52.hex_7e.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_pow
import Theorems.hex_ff.hex_94.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_pow
import Theorems.hex_86.hex_54.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_mem_jac
import Theorems.hex_26.hex_60.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_factorial_dvd
import Theorems.hex_9c.hex_0c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_dvd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulPowEq
open Ideal Reformulated.AutPerF
open scoped Nat
open MulPowEq.Bridge MulPowEq.Bridge.CrisLoc MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
theorem _root_.solution (x : Ainf p R) (hx : Ainf.theta p R x = 0) :
    ∃ c ∈ jacobson (⊥ : Ideal (Acris p R)), algebraMap (Ainf p R) (Acris p R) x ^ p = p * c := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := p_dvd_pow x hx
  refine ⟨c, mem_jac_of_pow (n := p) ?_, hc⟩
  have h1 : p ^ (p + 1) ∣ (p * p)! := by
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
    have : 1 ≤ padicValNat p p ! := by
      rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), pow_one]
      exact Nat.dvd_factorial hp.pos le_rfl
    omega
  obtain ⟨d, hd⟩ := (Nat.cast_dvd_cast (α := Acris p R) h1).trans (factorial_dvd (p * p) x hx)
  rw [pow_mul, hc, mul_pow, Nat.cast_pow, pow_succ, mul_assoc] at hd
  rw [Acris.p_pow_mul_cancel p hd]
  exact mul_mem_right _ _ p_mem_jac
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
