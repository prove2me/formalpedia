-- Prove2me | solution 1 for Formalism.ExponentWindows.greedyStep_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:22.289457+00:00
-- url     : https://prove2.me/submissions/28ff7a64-b9d6-4fd9-8337-e1344dd81779

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_68.hex_15.Thm_Formalism_ExponentWindows_exists_gt_of_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}
namespace Formalism.ExponentWindows
theorem _root_.solution (hn : 0 < n) (hF0 : F 0) (hFper : ∀ y, F (y + n) ↔ F y)
    (hAper : ∀ y, A (y + n) ↔ A y) (x : ℕ) :
    greedyStep j A F (x + n) = greedyStep j A F x + n := by
  classical
  unfold greedyStep
  have hC : (A (x + n + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + n + i)) ↔
      (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) := by
    have e1 : x + n + j = (x + j) + n := by ring
    rw [e1, hAper]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    have e2 : x + n + i = (x + i) + n := by ring
    rw [e2, hFper]
  by_cases h : A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)
  · rw [if_pos (hC.mpr h), if_pos h]; ring
  · rw [if_neg (mt hC.mp h), if_neg h]
    apply le_antisymm
    · obtain ⟨h1, h2⟩ := Nat.sInf_mem (exists_gt_of_periodic hn hF0 hFper x)
      exact Nat.sInf_le ⟨by omega, (hFper _).mpr h2⟩
    · obtain ⟨h1, h2⟩ := Nat.sInf_mem (exists_gt_of_periodic hn hF0 hFper (x + n))
      have key : sInf {y | x < y ∧ F y} ≤ sInf {y | x + n < y ∧ F y} - n := by
        apply Nat.sInf_le
        refine ⟨by omega, ?_⟩
        have := (hFper (sInf {y | x + n < y ∧ F y} - n)).mp
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this h2
      omega
end Formalism.ExponentWindows
