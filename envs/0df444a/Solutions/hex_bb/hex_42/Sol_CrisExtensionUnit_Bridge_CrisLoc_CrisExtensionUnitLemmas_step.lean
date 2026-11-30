-- Prove2me | solution 1 for CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:26.3536+00:00
-- url     : https://prove2.me/submissions/3997d996-7ba0-4d2c-932a-53b913d28b8e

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
import Theorems.hex_bf.hex_b6.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_geom_eq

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
namespace CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
theorem _root_.solution {A : Type*} [CommRing A] (p n : ℕ) (v w : A)
    (h : v ^ p ^ (n + 1) - 1 = (p : A) ^ (n + 1) * ((v - 1) * w)) :
    ∃ z : A, v ^ p ^ (n + 1 + 1) - 1 =
      (p : A) ^ (n + 1 + 1) * ((v - 1) * (w + (p : A) ^ n * ((v - 1) * z))) := by
  obtain ⟨c, hc⟩ := geom_eq p (v ^ p ^ (n + 1))
  refine ⟨w * w * c, ?_⟩
  rw [pow_succ p (n + 1), pow_mul, ← geom_sum_mul, hc, h]
  ring
end CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
