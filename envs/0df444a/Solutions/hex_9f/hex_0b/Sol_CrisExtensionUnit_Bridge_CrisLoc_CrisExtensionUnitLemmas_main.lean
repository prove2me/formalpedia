-- Prove2me | solution 1 for CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:00:04.041152+00:00
-- url     : https://prove2.me/submissions/19ad47e3-5711-485d-944a-16853b4fb11e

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
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
import Theorems.hex_f4.hex_77.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_p_dvd_pow
import Theorems.hex_51.hex_5a.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_log_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtensionUnit
universe u
open CrisExtensionUnit.Bridge CrisExtensionUnit.Bridge.CrisLoc CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
open Ideal Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
theorem _root_.solution [IsDomain R] [CharZero R] (η : tateModule p R) {B : Type*} [CommRing B]
    (g : Acris p R →+* B)
    (hg : IsUnit (g (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1)))) :
    ∃ F : Bcris p R →+* B, ∀ x : Acris p R, F (algebraMap _ _ x) = g x := by
  have he : PreTilt.untilt η.1 = 1 := η.2
  have hp : IsUnit (p : B) := by
    have h := map_dvd g (p_dvd_pow (AcrisZero.algebraMap_mem_pdIdeal (Ainf.teich p η.1 - 1)
      (by rw [map_sub, Ainf.theta_teich, he, map_one, sub_self])))
    rw [← IsScalarTower.algebraMap_apply, map_natCast, map_pow] at h
    exact isUnit_of_dvd_unit h (hg.pow _)
  have ht : IsUnit (g (Acris.logTeich η)) := by
    obtain ⟨L, hL, h⟩ := log_eq η
    rw [h, map_mul]
    exact hg.mul (hL.map g)
  refine ⟨Bcris.lift (BcrisPlus.lift g hp) (fun ε hε => ?_), fun x => ?_⟩
  · rw [BcrisPlus.lift_algebraMap]
    obtain ⟨a, rfl⟩ := hε.padicPow_surjective η
    rw [Acris.logTeich_padicPow, map_mul] at ht
    exact isUnit_of_mul_isUnit_right ht
  · rw [IsScalarTower.algebraMap_apply (Acris p R) (BcrisPlus p R) (Bcris p R),
      Bcris.lift_algebraMap, BcrisPlus.lift_algebraMap]
end CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
