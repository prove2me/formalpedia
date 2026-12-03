-- Prove2me | solution 1 for PadicIntHomExt.Bridge.padicInt_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:23:32.265303+00:00
-- url     : https://prove2.me/submissions/a25ae88c-71ff-4d22-a63a-c84614adf50c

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
open PadicIntHomExt
namespace PadicIntHomExt
namespace Bridge
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsHausdorff (Ideal.span {((l : ℕ) : A)}) A] (f g : ℤ_[l] →+* A), f = g := by
  intro l _ A _ hA f g
  refine RingHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine hA.haus _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
  have hx : x = ((PadicInt.appr x n : ℕ) : ℤ_[l]) + (l : ℤ_[l]) ^ n * y := by
    rw [← hy]; ring
  refine ⟨f y - g y, ?_⟩
  have h1 : f x = ((PadicInt.appr x n : ℕ) : A) + (l : A) ^ n * f y := by
    conv_lhs => rw [hx]
    rw [map_add, map_mul, map_pow, map_natCast, map_natCast]
  have h2 : g x = ((PadicInt.appr x n : ℕ) : A) + (l : A) ^ n * g y := by
    conv_lhs => rw [hx]
    rw [map_add, map_mul, map_pow, map_natCast, map_natCast]
  rw [h1, h2]; ring
end Bridge
end PadicIntHomExt
