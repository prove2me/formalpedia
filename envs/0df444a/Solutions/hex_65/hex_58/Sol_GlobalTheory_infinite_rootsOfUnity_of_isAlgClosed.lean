-- Prove2me | solution 1 for GlobalTheory.infinite_rootsOfUnity_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:13:49.11981+00:00
-- url     : https://prove2.me/submissions/887876e2-5a1b-4b0b-a833-1a7d540aeca8

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    {z : K | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}.Infinite := by
  have h : ∀ n : ℕ, ∃ z : K, IsPrimitiveRoot z (n + 1) := fun n =>
    HasEnoughRootsOfUnity.exists_primitiveRoot K (n + 1)
  choose f hf using h
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b hab
    have h1 := (hf a).eq_orderOf
    have h2 := (hf b).eq_orderOf
    rw [hab, ← h2] at h1
    omega
  · intro n
    exact ⟨n + 1, Nat.succ_pos n, (hf n).pow_eq_one⟩
end GlobalTheory
