-- Prove2me | solution 1 for GlobalTheory.FlagHook.iterate_pderiv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:46.806279+00:00
-- url     : https://prove2.me/submissions/16f7332f-b82b-4439-9cb8-65ecb95cd432

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {σ κ : Type} (i : σ) (n : ℕ) (S : Finset κ) (P : κ → MvPolynomial σ ℝ) :
    (pderiv i)^[n] (∑ k ∈ S, P k) = ∑ k ∈ S, (pderiv i)^[n] (P k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]
end GlobalTheory.FlagHook
