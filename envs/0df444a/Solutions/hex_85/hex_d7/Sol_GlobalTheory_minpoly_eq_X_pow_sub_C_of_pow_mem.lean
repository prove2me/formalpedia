-- Prove2me | solution 1 for GlobalTheory.minpoly_eq_X_pow_sub_C_of_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:37.968912+00:00
-- url     : https://prove2.me/submissions/28d5cfe6-96d7-4f27-b7bf-df41b398af4f

import Mathlib
import Definitions.hex_2a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootOfDerivationZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial IntermediateField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Subfield K) (hM : ∀ y : K, y ^ p ∈ M) (x : K) (hx : x ∉ M) :
    minpoly M x = X ^ p - C (⟨x ^ p, hM x⟩ : M) := by
  have hp : p.Prime := Fact.out
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    apply hx
    have h1 : (b : K) ^ p = x ^ p := by
      have := congrArg (fun z : M => (z : K)) hb
      simpa using this
    have h2 : (b : K) = x := frobenius_inj K p (by simpa [frobenius_def] using h1)
    rw [← h2]; exact b.2
  · simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  · exact monic_X_pow_sub_C _ hp.ne_zero
end GlobalTheory
