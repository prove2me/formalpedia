-- Prove2me | solution 1 for PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:43:42.357789+00:00
-- url     : https://prove2.me/submissions/cb7a264c-6c38-4499-8333-df3754522097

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
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_9a.hex_16.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_isUnit_of_mem
import Theorems.hex_b1.hex_8d.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_p_mem
import Theorems.hex_55.hex_f3.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_mem_rad
import Theorems.hex_8b.hex_6b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_exists_pow_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowMulEqZero
open Ideal Reformulated.AutPerF
open scoped Nat
open PowMulEqZero.Bridge PowMulEqZero.Bridge.CrisLoc PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
theorem _root_.solution [IsDomain R] (e : Tilt p R) (he : PreTilt.untilt e = 1) {z : Acris p R}
    (hz : (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) ^ p - 1) * z = 0) :
    (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) - 1) * z = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, c, hc⟩ := exists_pow_dvd e he
  have hm : algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) - 1 ∈
      (span {(p : Acris p R)}).radical := by
    have := mem_rad (Ainf.teich p e - 1) (by rw [map_sub, Ainf.theta_teich, he, map_one, sub_self])
    rwa [map_sub, map_one] at this
  obtain ⟨m, hmu⟩ : ∃ m, algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) = m + 1 :=
    ⟨_, (sub_add_cancel _ 1).symm⟩
  rw [hmu] at hz
  rw [hmu, add_sub_cancel_right] at hc hm ⊢
  obtain ⟨h, hh⟩ := expand hp m
  have hpp : m ^ p = m ^ (p - 1) * m := by rw [pow_sub_one_mul hp.ne_zero]
  have h1 : (p * (1 + m * h) - (-m ^ (p - 1))) * (m * z) = 0 := by
    rw [hh, hpp] at hz
    linear_combination hz
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (p * (1 + m * h)) (-m ^ (p - 1)) k
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 + m * h) k
  have h2 : (p : Acris p R) ^ k * ((1 + (m * (h * g) - p * ((-1) ^ k * c))) * (m * z)) =
      p ^ k * 0 := by
    rw [neg_pow, hc, mul_pow] at hd
    linear_combination (m * z) * hd + d * h1 - (p : Acris p R) ^ k * (m * z) * hg
  exact (isUnit_of_mem (sub_mem (Ideal.mul_mem_right _ _ hm)
    (Ideal.mul_mem_right _ _ p_mem))).mul_right_eq_zero.1 (Acris.p_pow_mul_cancel k h2)
end PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
