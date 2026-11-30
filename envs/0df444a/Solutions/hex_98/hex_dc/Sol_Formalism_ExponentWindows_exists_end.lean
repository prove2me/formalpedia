-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:08:01.75553+00:00
-- url     : https://prove2.me/submissions/db29e70f-376d-4a5a-a3f4-4a3bbe3dafb8

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop}
namespace Formalism.ExponentWindows
theorem _root_.solution (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k'))
    (t : ZMod n) (ht : thick t) :
    ∃ k : ℕ, k ≤ j ∧ thick (t + k) ∧ ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (t + k + k') := by
  by_cases hg : ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (t + k')
  · exact ⟨0, Nat.zero_le _, by simpa using ht, by simpa using hg⟩
  · push Not at hg
    obtain ⟨k, hk1, hk2, hk⟩ := hg
    refine ⟨k, hk2, hk, ?_⟩
    intro k' h1 h2 hk'
    have e1 : t + (k : ZMod n) + k' - k' = t + k := by ring
    have e2 : t + (k : ZMod n) + k' - k' - k = t := by ring
    have := H _ hk' k' h1 h2 (by rw [e1]; exact hk) k hk1 hk2
    rw [e2] at this
    exact this ht
end Formalism.ExponentWindows
