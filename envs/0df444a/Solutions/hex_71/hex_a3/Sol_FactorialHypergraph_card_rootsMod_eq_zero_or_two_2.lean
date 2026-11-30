-- Prove2me | solution 2 for FactorialHypergraph.card_rootsMod_eq_zero_or_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:44:05.265126+00:00
-- url     : https://prove2.me/submissions/761103ca-4438-4390-83b5-f8dbfe423a0e

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 0 ∨ (rootsMod p).card = 2 := by
  by_cases hne : (rootsMod p).Nonempty
  · right
    obtain ⟨r, hr⟩ := hne
    simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hneq : r ≠ -3 - r := by
      intro h
      have h2 : 2 * r + 3 = 0 := by linear_combination h
      have h5 : (5 : ZMod p) = 0 := by linear_combination (2 * r + 3) * h2 - 4 * hr
      have h5' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h5
      rw [ZMod.natCast_eq_zero_iff] at h5'
      have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : (5:ℕ).Prime)).1 h5'
      exact hp5 this
    have hset : rootsMod p = {r, -3 - r} := by
      ext s
      simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hs
        have : (s - r) * (s - (-3 - r)) = 0 := by linear_combination hs - hr
        rcases mul_eq_zero.1 this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact hr
        · linear_combination hr
    rw [hset, Finset.card_pair hneq]
  · left
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

