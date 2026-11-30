-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:37:29.04337+00:00
-- url     : https://prove2.me/submissions/ac161dd7-a264-4868-a794-eddfa25802f4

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (T : Module.End LL W) (p : Submodule LL W) (hp : ∀ v ∈ p, T v ∈ p)
    (P : Polynomial LL) {v : W} (hv : v ∈ p) : Polynomial.aeval T P v ∈ p := by
  have hpow : ∀ n : ℕ, ∀ w ∈ p, (T ^ n) w ∈ p := by
    intro n
    induction n with
    | zero => intro w hw; rw [pow_zero]; exact hw
    | succ n ih => intro w hw; rw [pow_succ']; exact hp _ (ih w hw)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply]; exact p.add_mem hP hQ
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    first
      | (show a • (T ^ n) v ∈ p
         exact p.smul_mem a (hpow n v hv))
      | (rw [Module.End.mul_apply, Module.algebraMap_end_apply]
         exact p.smul_mem a (hpow n v hv))
      | (simp only [LinearMap.mul_apply, Module.algebraMap_end_apply]
         exact p.smul_mem a (hpow n v hv))
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
