-- Prove2me | solution 1 for FiltrationNeg.Bridge.CrisLoc.FiltrationNegIff.mem_fil_neg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:16.007324+00:00
-- url     : https://prove2.me/submissions/fb312afe-a418-4702-9ee6-e0cbfe4a9ce6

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
import Theorems.hex_c0.hex_a4.Thm_Reformulated_AutPerF_Bcris_mem_fil_iff
import Theorems.hex_dc.hex_2b.Thm_Reformulated_AutPerF_BdR_mem_fil_iff
import Theorems.hex_84.hex_50.Thm_Reformulated_AutPerF_Bst_mem_fil_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FiltrationNeg
open FiltrationNeg.Bridge FiltrationNeg.Bridge.CrisLoc FiltrationNeg.Bridge.CrisLoc.FiltrationNegIff
open Reformulated.AutPerF Ideal
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
namespace FiltrationNeg.Bridge.CrisLoc.FiltrationNegIff
theorem _root_.solution (b : AinfInv p R) (hb : AinfInv.kerTheta p R = Ideal.span {b}) (n : ℕ)
    (x : BdR p R) :
    x ∈ BdR.fil p R (-(n : ℤ)) ↔ ∃ y : BdRPlus p R,
      x * algebraMap (BdRPlus p R) (BdR p R) (algebraMap (AinfInv p R) (BdRPlus p R) b) ^ n =
        algebraMap (BdRPlus p R) (BdR p R) y := by
  have h : RingHom.ker (BdRPlus.theta p R) =
      Ideal.span {algebraMap (AinfInv p R) (BdRPlus p R) b} := by
    have h1 := congrArg (Ideal.map (algebraMap (AinfInv p R) (BdRPlus p R))) hb
    rw [BdRPlus.ker_theta_eq_map, h1, Ideal.map_span, Set.image_singleton]
  have h0 := pow_ne_zero n (BdR.algebraMap_ne_zero h)
  rw [BdR.mem_fil_iff h, zpow_neg, zpow_natCast]
  refine exists_congr fun c => ?_
  rw [eq_inv_mul_iff_mul_eq₀ h0, mul_comm]
end FiltrationNeg.Bridge.CrisLoc.FiltrationNegIff
