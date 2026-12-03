-- Prove2me | solution 1 for UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas.isUnit_teich_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:23.725137+00:00
-- url     : https://prove2.me/submissions/33b0d38d-3395-43c1-8e27-2345073eb5af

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
import Theorems.hex_81.hex_6e.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_dvd_p_mul_log
import Theorems.hex_fc.hex_93.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_isUnit_logTeich_of_seq
import Theorems.hex_cb.hex_a0.Thm_Reformulated_AutPerF_Bcris_isUnit_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootLog
open Ideal Reformulated.AutPerF
open UnitOfRootLog.Bridge UnitOfRootLog.Bridge.CrisLoc UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
theorem _root_.solution (e : Tilt p R) (he : e.untilt = 1) (hne : e ≠ 1) :
    IsUnit (((algebraMap (Acris p R) (Bcris p R)).comp (algebraMap (Ainf p R) (Acris p R)))
      (WittVector.teichmuller p e - 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, Tilt.seq n e ≠ 1 := by
    by_contra! h
    exact hne (Tilt.ext_seq fun n => by rw [h n, map_one])
  have h1 := isUnit_logTeich_of_seq n (⟨e, he⟩ : tateModule p R) hn
  have h2 := map_dvd (algebraMap (Acris p R) (Bcris p R))
    (dvd_p_mul_log (Ainf.teich p e) (by rw [Ainf.theta_teich]; exact he))
  rw [map_mul, map_natCast] at h2
  exact isUnit_of_dvd_unit h2 (Bcris.isUnit_p.mul h1)
end UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
