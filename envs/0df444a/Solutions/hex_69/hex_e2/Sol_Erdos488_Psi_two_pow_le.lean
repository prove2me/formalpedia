-- Prove2me | solution 1 for Erdos488.Psi_two_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:20.677148+00:00
-- url     : https://prove2.me/submissions/1efc0ec6-d20d-41fd-ad45-1941d19ee6c4

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma prime_lt_of_mem_S {u p : ℕ} (hu : u ∈ S) (hp : p.Prime) (hpu : p ∣ u) : p < 62 :=
  Nat.mem_smoothNumbers'.1 hu p hp hpu

end Erdos488
end

open Finset Filter Topology
open scoped Classical
open Erdos488
theorem solution (L : ℕ) : Psi (2 ^ L) ≤ (L + 1) ^ (Nat.primesBelow 62).card := by
  unfold Psi
  set P := Nat.primesBelow 62
  let f : ℕ → (P → ℕ) := fun u p => u.factorization p
  have hcard : #(Fintype.piFinset fun _ : P => range (L + 1)) = (L + 1) ^ P.card := by
    simp [Fintype.card_piFinset]
  rw [← hcard]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 hu))
    simp only [mem_coe, Fintype.mem_piFinset, mem_range]
    intro p
    have hp : (p : ℕ).Prime := (Nat.mem_primesBelow.1 p.2).2
    have h1 : 2 ^ u.factorization p ≤ u :=
      (Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.le_of_dvd hu1 (Nat.ordProj_dvd u p))
    have h2 : 2 ^ u.factorization p ≤ 2 ^ L := h1.trans hu2
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
    show u.factorization p < L + 1
    omega
  · intro a ha b hb hab
    obtain ⟨⟨ha1, -⟩, ha3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 ha))
    obtain ⟨⟨hb1, -⟩, hb3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 hb))
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p.Prime
    · by_cases hp62 : p < 62
      · have hmem : p ∈ P := Nat.mem_primesBelow.2 ⟨hp62, hp⟩
        exact congrFun hab ⟨p, hmem⟩
      · have hna : ¬ p ∣ a := fun h => hp62 (prime_lt_of_mem_S ha3 hp h)
        have hnb : ¬ p ∣ b := fun h => hp62 (prime_lt_of_mem_S hb3 hp h)
        rw [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
