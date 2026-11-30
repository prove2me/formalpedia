-- Prove2me | solution 1 for Formalism.ExponentWindows.greedyStep_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:26.253799+00:00
-- url     : https://prove2.me/submissions/b7201f69-0ab1-452e-acad-3692e8fb8b2c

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
theorem _root_.solution (hFA : ∀ y, F y → A y) (hn : 0 < n) (hF0 : F 0)
    (hFper : ∀ y, F (y + n) ↔ F y)
    (hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i))
    (hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
      ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
      ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y)
    (x : ℕ) (hAx : A x) (hIx : ∀ i, 1 ≤ i → i < j → ¬ F (x + i)) :
    x + j ≤ greedyStep j A F x ∧ greedyStep j A F x ≤ x + 3 * j + 1 ∧
    A (greedyStep j A F x) ∧ (∀ i, 1 ≤ i → i < j → ¬ F (greedyStep j A F x + i)) ∧
    (∀ y, F y → x < y → greedyStep j A F x ≤ y) := by
  classical
  unfold greedyStep
  split_ifs with hC
  · refine ⟨le_rfl, by omega, hC.1, ?_, ?_⟩
    · intro i hi1 hi2 hFi
      exact hC.2 (j + i) (by omega) (by omega) (by simpa [add_assoc] using hFi)
    · intro y hy hxy
      by_contra hlt
      push Not at hlt
      exact hIx (y - x) (by omega) (by omega) (by rwa [Nat.add_sub_cancel' hxy.le])
  · have hne := exists_gt_of_periodic hn hF0 hFper x
    obtain ⟨hlt, hFs⟩ := Nat.sInf_mem hne
    have hmin : ∀ y, x < y → F y → sInf {y | x < y ∧ F y} ≤ y :=
      fun y h1 h2 => Nat.sInf_le ⟨h1, h2⟩
    refine ⟨?_, ?_, hFA _ hFs, hsp _ hFs, fun y hy hxy => hmin y hxy hy⟩
    · by_contra h
      push Not at h
      exact hIx (sInf {y | x < y ∧ F y} - x) (by omega) (by omega)
        (by rwa [Nat.add_sub_cancel' hlt.le])
    · obtain ⟨y, h1, h2, h3⟩ := hup x hAx hIx hC
      exact (hmin y h1 h3).trans h2
end Formalism.ExponentWindows
