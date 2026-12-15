-- Prove2me | solution 1 for Erdos528.IsBridge.append
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:51.761886+00:00
-- url     : https://prove2.me/submissions/288c0ce6-5606-4704-9f31-9a358e2abc51

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

section Bridges

lemma pos_zero {n : ℕ} (w : Fin n → Step k) : pos w 0 = 0 := by simp [pos]

lemma IsBridge.le_end {i : Fin k} {n : ℕ} {w : Fin n → Step k} (hw : IsBridge i w) {j : ℕ}
    (hj : j ≤ n) : pos w j i ≤ pos w n i ∧ 0 ≤ pos w j i := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [pos_zero]
    · simpa [pos_zero] using (hw.2 n hn0 le_rfl).1.le
  · exact ⟨(hw.2 j hj0 hj).2, (hw.2 j hj0 hj).1.le⟩

lemma left_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    left (Fin.append t u) = t := by
  funext j; simp [left]

lemma right_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    right (Fin.append t u) = u := by
  funext j; simp [right]

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution {i : Fin k} {m n : ℕ} {t : Fin m → Step k} {u : Fin n → Step k}
    (ht : IsBridge i t) (hu : IsBridge i u) : IsBridge i (Fin.append t u) := by
  set w := Fin.append t u
  have hL : ∀ j, j ≤ m → pos w j = pos t j := fun j hj => by
    rw [← pos_left w hj, left_append]
  have hR : ∀ j, pos w (m + j) = pos t m + pos u j := fun j => by
    rw [pos_add, right_append, hL m le_rfl]
  -- every point of the second half lies strictly beyond every point of the first half
  have hsep : ∀ a, a ≤ m → ∀ j, 1 ≤ j → j ≤ n → pos w a i < pos w (m + j) i := by
    intro a ha j hj1 hjn
    rw [hL a ha, hR j, Pi.add_apply]
    have := (ht.le_end ha).1
    have := (hu.2 j hj1 hjn).1
    linarith
  refine ⟨?_, ?_⟩
  · -- self-avoidance, by cases on which halves the two times lie in
    have key : ∀ a, a ≤ m + n → ∀ b, b ≤ m + n → a ≤ b → pos w a = pos w b → a = b := by
      intro a ha b hb hab h
      by_cases hbm : b ≤ m
      · rw [hL a (by omega), hL b hbm] at h
        exact ht.1 a (by omega) b hbm h
      · obtain ⟨j, rfl⟩ : ∃ j, b = m + j := ⟨b - m, by omega⟩
        by_cases ham : a ≤ m
        · have := hsep a ham j (by omega) (by omega)
          rw [h] at this; exact absurd this (lt_irrefl _)
        · obtain ⟨j', rfl⟩ : ∃ j', a = m + j' := ⟨a - m, by omega⟩
          rw [hR, hR] at h
          have := hu.1 j' (by omega) j (by omega) (add_left_cancel h)
          omega
    intro a ha b hb h
    rcases le_total a b with hab | hab
    · exact key a ha b hb hab h
    · exact (key b hb a ha hab h.symm).symm
  · intro j hj1 hjn
    have hend : pos w (m + n) i = pos t m i + pos u n i := by rw [hR, Pi.add_apply]
    have hu0 := (hu.le_end (le_refl n)).2
    by_cases hjm : j ≤ m
    · rw [hL j hjm, hend]
      have := (ht.2 j hj1 hjm)
      constructor <;> linarith
    · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
      rw [hR, hend, Pi.add_apply]
      have := hu.2 j' (by omega) (by omega)
      have := (ht.le_end (le_refl m)).2
      constructor <;> linarith
