-- Prove2me | solution 1 for Erdos528.f_succ_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:51.619897+00:00
-- url     : https://prove2.me/submissions/6c4fb9d8-9358-4de8-9131-98c2e54e811f

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

lemma Step.vec_rev (s : Step k) : s.rev.vec = -s.vec := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [Step.vec, Step.rev, Pi.single_neg]

section Cut

variable {m n : ℕ}

end Cut

lemma IsSAW.no_reversal {n : ℕ} {w : Fin (n + 2) → Step k} (hw : IsSAW w) :
    w (Fin.last (n + 1)) ≠ (w ⟨n, by omega⟩).rev := by
  intro h
  have h2 : pos w (n + 2) = pos w n := by
    rw [pos, sum_range_succ, sum_range_succ, ← pos]
    simp only [stepVec, show n < n + 2 by omega, show n + 1 < n + 2 by omega, dif_pos]
    have : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [this, h, Step.vec_rev]
    abel
  have := hw (n + 2) le_rfl n (by omega) h2
  omega

lemma card_step : Fintype.card (Step k) = 2 * k := by
  simp [Step, mul_comm]

section Bridges

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (n k : ℕ) : f (n + 2) k ≤ (2 * k - 1) * f (n + 1) k := by
  unfold f
  refine card_le_mul_card_image_of_maps_to (f := fun w : Fin ((n + 1) + 1) → Step k => left w)
    ?_ _ ?_
  · intro w hw
    simp only [saws, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.left
  · intro p _
    set s := (saws k (n + 2)).filter (fun w => left (m := n + 1) (n := 1) w = p)
    have hmaps : ∀ w ∈ s, w (Fin.last (n + 1)) ∈ (univ : Finset (Step k)).erase (p ⟨n, by omega⟩).rev := by
      intro w hw
      simp only [s, saws, mem_filter, mem_univ, true_and] at hw
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rw [← hw.2]
      exact hw.1.no_reversal
    have hinj : Set.InjOn (fun w : Fin (n + 2) → Step k => w (Fin.last (n + 1))) s := by
      intro w hw w' hw' h
      simp only [s, coe_filter, saws, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
      refine left_right_inj (m := n + 1) (n := 1) (hw.2.trans hw'.2.symm) ?_
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact h
    calc s.card ≤ ((univ : Finset (Step k)).erase (p ⟨n, by omega⟩).rev).card :=
          card_le_card_of_injOn _ hmaps hinj
      _ = 2 * k - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, card_step]
