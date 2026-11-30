-- Prove2me | solution 1 for GlobalTheory.pow_eq_self_of_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:16.306403+00:00
-- url     : https://prove2.me/submissions/4336d571-a9bb-4acd-9eda-a3c983063abc

import Mathlib
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] (M : Ideal R) (h : M ≤ M ^ 2) :
    ∀ k : ℕ, M ^ (k + 1) = M := by
  have h2 : M * M = M := by
    rw [← sq]; exact le_antisymm (Ideal.pow_le_self two_ne_zero) h
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, h2]
end GlobalTheory
