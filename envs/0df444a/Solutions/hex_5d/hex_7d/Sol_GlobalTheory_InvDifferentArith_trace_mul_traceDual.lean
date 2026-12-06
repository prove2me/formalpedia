-- Prove2me | solution 1 for GlobalTheory.InvDifferentArith.trace_mul_traceDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:45:53.77657+00:00
-- url     : https://prove2.me/submissions/f762002e-e289-403c-a5fc-d387cd1b402b

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.InvDifferentArith
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.InvDifferentArith
theorem _root_.solution (a : 𝓞 E) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    Algebra.trace ℚ E ((a : E) * (integralBasis E).traceDual k) =
      (((RingOfIntegers.basis E).repr a k : ℤ) : ℚ) := by
  have h := ((integralBasis E).traceDual).traceDual_repr_apply (algebraMap (𝓞 E) E a) k
  rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply, Algebra.traceForm_apply] at h
  rw [← eq_intCast (algebraMap ℤ ℚ), h]
end GlobalTheory.InvDifferentArith
