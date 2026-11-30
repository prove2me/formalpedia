-- Prove2me | solution 1 for FactorialHypergraph.Tset_eq_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:19:15.099532+00:00
-- url     : https://prove2.me/submissions/f622b61d-70bd-4677-bee7-1d155f4f057c

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_d1.hex_0c.Thm_FactorialHypergraph_mem_Tset

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (L m a : ℕ) (hm : 0 < m) :
    Tset L m a =
      Finset.Ico (if a = 0 then 1 else 0) (if a ≤ L then (L - a) / m + 1 else 0) := by
  ext t
  rw [mem_Tset hm, Finset.mem_Ico]
  have hdiv : ∀ x : ℕ, m * t ≤ x ↔ t < x / m + 1 := by
    intro x
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm, Nat.mul_comm]
  by_cases ha : a ≤ L
  · rw [if_pos ha]
    have key : (a + m * t ≤ L) ↔ (t < (L - a) / m + 1) := by
      rw [← hdiv (L - a)]; omega
    by_cases h0 : a = 0
    · subst h0
      rw [if_pos rfl]
      have hone : (1 ≤ 0 + m * t) ↔ 1 ≤ t := by
        constructor
        · intro h
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · simp at h
          · exact ht
        · intro h
          have : m * 1 ≤ m * t := Nat.mul_le_mul_left m h
          omega
      rw [hone, key]
    · rw [if_neg h0]
      rw [key]
      constructor
      · rintro ⟨-, h2⟩; exact ⟨Nat.zero_le _, h2⟩
      · rintro ⟨-, h2⟩; exact ⟨by omega, h2⟩
  · rw [if_neg ha]
    constructor
    · rintro ⟨-, h2⟩; omega
    · rintro ⟨-, h2⟩; omega
end FactorialHypergraph
