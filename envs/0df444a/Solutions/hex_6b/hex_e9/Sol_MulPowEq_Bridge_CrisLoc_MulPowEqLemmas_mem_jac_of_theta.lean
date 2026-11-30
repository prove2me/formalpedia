-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.mem_jac_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:57:13.687187+00:00
-- url     : https://prove2.me/submissions/9c5e34a0-c777-4161-a6aa-9dbbccc24631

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
    algebraMap (Ainf p R) (Acris p R) x ∈ jacobson (⊥ : Ideal (Acris p R)) := by
  obtain ⟨c, hc⟩ := p_dvd_pow x hx
  exact mem_jac_of_pow (n := p) (by rw [hc]; exact mul_mem_right _ _ p_mem_jac)
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
