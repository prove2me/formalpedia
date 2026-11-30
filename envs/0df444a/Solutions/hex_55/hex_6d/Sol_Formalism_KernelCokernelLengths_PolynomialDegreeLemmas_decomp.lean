-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.PolynomialDegreeLemmas.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:20.222927+00:00
-- url     : https://prove2.me/submissions/e5f50690-5d68-404b-9c1f-7d60d6a1008e

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b1.hex_15.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_PdFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.PolynomialDegreeLemmas
open Polynomial
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
namespace Formalism.KernelCokernelLengths.PolynomialDegreeLemmas
theorem _root_.solution (d : Module.End O V) (P : O[X]) (v : V) :
    aeval d P v = P.eval 0 • v + aeval d P.divX (d v) := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add P]
  rw [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, ← Polynomial.coeff_zero_eq_eval_zero, add_comm]
end Formalism.KernelCokernelLengths.PolynomialDegreeLemmas
