-- Prove2me | solution 1 for Erdos488.mem_window_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:20.845729+00:00
-- url     : https://prove2.me/submissions/8593a1d2-9bb2-414c-8df5-cda76a0bd8a8

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

/-- Every positive integer below 67 is 61-smooth (62, …, 66 are not prime). -/
lemma mem_S_of_lt_67 {t : ℕ} (ht : 0 < t) (ht' : t < 67) : t ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpt
  have : p ≤ 66 := (Nat.le_of_dvd ht hpt).trans (by omega)
  by_contra h
  interval_cases p <;> norm_num at hp

end Erdos488
end

open Finset
open scoped Classical
open Erdos488
theorem solution {T a k : ℕ} (ha : a ∈ S) (hTa : T < a) (hk : 1 ≤ k)
    (hkn : k ≤ 67 * T - 1) (hak : a ∣ k) : k ∈ S ∧ T < k := by
  obtain ⟨t, rfl⟩ := hak
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have ht : t < 67 := by
    by_contra h
    push Not at h
    have : (T + 1) * 67 ≤ a * t := Nat.mul_le_mul (by omega) h
    omega
  exact ⟨Nat.mul_mem_smoothNumbers ha (mem_S_of_lt_67 ht0 ht),
    lt_of_lt_of_le hTa (Nat.le_mul_of_pos_right a ht0)⟩
