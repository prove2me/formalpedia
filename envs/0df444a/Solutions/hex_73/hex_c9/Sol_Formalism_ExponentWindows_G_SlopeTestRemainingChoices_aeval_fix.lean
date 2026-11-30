-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:12:24.831046+00:00
-- url     : https://prove2.me/submissions/abe1294c-e17d-4b3f-8a72-881c84c4e748

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_8d.hex_da.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pow_fix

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
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution {W : Type} [AddCommGroup W] [Module LL W] (T : Module.End LL W) (v : W)
    (h : T v = v) (P : Polynomial LL) : Polynomial.aeval T P v = P.eval 1 • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, one_pow, mul_one]
    first
      | (show a • (T ^ n) v = a • v
         rw [pow_fix T v h n])
      | (rw [Module.End.mul_apply, Module.algebraMap_end_apply, pow_fix T v h n])
      | simp [Module.algebraMap_end_apply, pow_fix T v h n]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
