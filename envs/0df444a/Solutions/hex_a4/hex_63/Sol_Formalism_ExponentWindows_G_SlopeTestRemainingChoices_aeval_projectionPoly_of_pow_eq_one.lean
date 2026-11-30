-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:01.146836+00:00
-- url     : https://prove2.me/submissions/e3031508-feef-4283-9f7c-b49600fcb763

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_47.hex_c3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_prod_one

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
theorem _root_.solution (T : Module.End LL W) (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ)
    (hT : T ^ (ℓ ^ E) = 1) (v : W) :
    Polynomial.aeval T (PPoly u ℓ E JS) v =
      (∏ i ∈ JS.erase 0, (1 - ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) •
        (∑ k ∈ Finset.range (ℓ ^ E), (T ^ k) v) := by
  have key := aeval_prod_one T (ℓ ^ E) hT (JS.erase 0)
    (fun i => ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))
  unfold PPoly
  rw [map_mul, key, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply, map_sum]
  first
    | (rw [LinearMap.sum_apply]
       simp only [Polynomial.aeval_X_pow])
    | simp [Polynomial.aeval_X_pow]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
