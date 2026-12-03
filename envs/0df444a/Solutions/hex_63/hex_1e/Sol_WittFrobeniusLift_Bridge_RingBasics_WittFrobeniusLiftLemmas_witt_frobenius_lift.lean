-- Prove2me | solution 1 for WittFrobeniusLift.Bridge.RingBasics.WittFrobeniusLiftLemmas.witt_frobenius_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:23:42.845396+00:00
-- url     : https://prove2.me/submissions/940ce339-6d93-4b12-beab-353309a43041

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
open WittFrobeniusLift
open WittFrobeniusLift.Bridge WittFrobeniusLift.Bridge.RingBasics WittFrobeniusLift.Bridge.RingBasics.WittFrobeniusLiftLemmas
namespace WittFrobeniusLift.Bridge.RingBasics.WittFrobeniusLiftLemmas
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] (x : WittVector p k) :
    ∃ z : WittVector p k, WittVector.frobenius x = x ^ p + (p : WittVector p k) * z := by
  have h0 : WittVector.constantCoeff (WittVector.frobenius x - x ^ p) = 0 := by
    rw [map_sub, map_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.coeff_frobenius_charP, sub_self]
  have h1 : WittVector.frobenius x - x ^ p ∈ Ideal.span {(p : WittVector p k)} :=
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 h0
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 h1
  exact ⟨z, by rw [← hz]; ring⟩
end WittFrobeniusLift.Bridge.RingBasics.WittFrobeniusLiftLemmas
