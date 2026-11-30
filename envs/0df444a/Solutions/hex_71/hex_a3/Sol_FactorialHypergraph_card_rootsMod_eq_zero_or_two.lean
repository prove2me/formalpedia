-- Prove2me | solution 1 for FactorialHypergraph.card_rootsMod_eq_zero_or_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:55.227851+00:00
-- url     : https://prove2.me/submissions/f046ed89-33a5-4451-8d60-d54332fc2c39

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_a2.hex_bb.Thm_FactorialHypergraph_card_rootsMod_eq_one_add_chi
import Theorems.hex_92.hex_46.Thm_FactorialHypergraph_card_rootsMod_eq_two_iff

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 0 ∨ (rootsMod p).card = 2 := by
  by_cases h : p % 5 = 1 ∨ p % 5 = 4
  · exact Or.inr ((card_rootsMod_eq_two_iff p hp2 hp5).mpr h)
  · left
    have hp' : Nat.Prime p := Fact.out
    have hne0 : p % 5 ≠ 0 := by
      intro h0
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp').mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
      rw [legendreSym.mod 5 (p : ℤ)]
      norm_num [Int.natCast_mod]
    have hcard := card_rootsMod_eq_one_add_chi p hp2
    have hchi : legendreSym 5 (p : ℤ) = -1 := by
      rw [hmod]
      push_neg at h
      interval_cases h5 : (p % 5) <;> simp_all <;> norm_num
    rw [hchi] at hcard
    omega
end FactorialHypergraph
