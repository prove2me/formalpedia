-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_prod_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:31:47.453457+00:00
-- url     : https://prove2.me/submissions/bffaf685-bebe-4f35-8ea7-5941e54aebcd

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (T : Module.End LL W) (N : ℕ) (I : Finset ℤ) (c : ℤ → LL) (i : ℤ) (hi : i ∈ I)
    (hT : T ^ N = algebraMap LL (Module.End LL W) (c i)) :
    Polynomial.aeval T (∏ j ∈ I, ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c j))) = 0 := by
  rw [← Finset.mul_prod_erase I (fun j => (Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c j)) hi]
  simp only [map_mul]
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hT, sub_self, zero_mul]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
