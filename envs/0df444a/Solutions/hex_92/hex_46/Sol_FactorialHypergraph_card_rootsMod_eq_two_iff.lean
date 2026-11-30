-- Prove2me | solution 1 for FactorialHypergraph.card_rootsMod_eq_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:02.107593+00:00
-- url     : https://prove2.me/submissions/c7235500-3039-425a-82e3-84c90e20d0c7

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_a2.hex_bb.Thm_FactorialHypergraph_card_rootsMod_eq_one_add_chi

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 2 ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
  have hp' : Nat.Prime p := Fact.out
  have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod 5 (p : ℤ)]
    norm_num [Int.natCast_mod]
  have hne0 : p % 5 ≠ 0 := by
    intro h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp').mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hcard := card_rootsMod_eq_one_add_chi p hp2
  constructor
  · intro h
    rw [h] at hcard
    have hchi : legendreSym 5 (p : ℤ) = 1 := by omega
    rw [hmod] at hchi
    interval_cases h5 : (p % 5)
    · omega
    · simp
    · exact absurd hchi (by norm_num)
    · exact absurd hchi (by norm_num)
    · simp
  · intro h
    have hchi : legendreSym 5 (p : ℤ) = 1 := by
      rw [hmod]
      rcases h with h | h <;> rw [h] <;> norm_num
    rw [hchi] at hcard
    omega
end FactorialHypergraph
