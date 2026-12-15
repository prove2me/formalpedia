-- Prove2me | solution 1 for Erdos488.le_Psi_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:20.747657+00:00
-- url     : https://prove2.me/submissions/d2ce835f-ede0-4373-aafc-b601023dd598

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma two_pow_mem_S (i : ℕ) : 2 ^ i ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpi
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpi)]
  norm_num

end Erdos488
end

open Finset Filter Topology
open scoped Classical
open Erdos488
theorem solution (L : ℕ) : L + 1 ≤ Psi (2 ^ L) := by
  unfold Psi
  have hinj : Set.InjOn (fun i : ℕ => 2 ^ i) (range (L + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.pow_right_injective le_rfl h
  rw [← card_range (L + 1), ← card_image_of_injOn hinj]
  apply card_le_card
  intro x hx
  simp only [mem_image, mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [mem_filter, mem_Icc]
  exact ⟨⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega)⟩, two_pow_mem_S i⟩
