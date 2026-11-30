-- Prove2me | solution 1 for GlobalTheory.isIntegral_of_pow_mem_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:01.759477+00:00
-- url     : https://prove2.me/submissions/fbcf7384-5278-4760-992f-0d9cb1d00115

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
theorem _root_.solution {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    (M : Subfield K) (hM : ∀ y : K, y ^ p ∈ M) (x : K) : IsIntegral M x := by
  have hp : p.Prime := Fact.out
  refine ⟨X ^ p - C (⟨x ^ p, hM x⟩ : M), monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
  rw [← aeval_def]
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self _
end GlobalTheory
