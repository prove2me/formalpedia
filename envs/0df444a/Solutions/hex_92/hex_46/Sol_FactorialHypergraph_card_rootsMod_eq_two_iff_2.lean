-- Prove2me | solution 2 for FactorialHypergraph.card_rootsMod_eq_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:45:01.249852+00:00
-- url     : https://prove2.me/submissions/fe977514-6846-4bf5-b432-337a7cbc04e0

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem zmod5_sq_facts_aux : IsSquare (1:ZMod 5) ∧ ¬IsSquare (2:ZMod 5) ∧ ¬IsSquare (3:ZMod 5) ∧ IsSquare (4:ZMod 5) := by
  decide

theorem rootsMod_zero_or_two_aux (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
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

theorem solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (rootsMod p).card = 2 ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsq : (rootsMod p).card = 2 ↔ IsSquare (5 : ZMod p) := by
    constructor
    · intro hc
      have hne : (rootsMod p).Nonempty := by
        rw [← Finset.card_pos, hc]; norm_num
      obtain ⟨r, hr⟩ := hne
      simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨2 * r + 3, by linear_combination (-4) * hr⟩
    · rintro ⟨s, hs⟩
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro h
        have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at h'
        exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')
      have hroot : (s - 3) / 2 ∈ rootsMod p := by
        simp only [rootsMod, Finset.mem_filter, Finset.mem_univ, true_and]
        field_simp
        linear_combination (-1 : ZMod p) * hs
      rcases rootsMod_zero_or_two_aux p hp2 hp5 with h0 | h2'
      · rw [Finset.card_eq_zero] at h0; rw [h0] at hroot; simp at hroot
      · exact h2'
  rw [hsq]
  have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  have e5 : ((5 : ℕ) : ZMod p) = (5 : ZMod p) := by norm_cast
  rw [e5] at hqr
  rw [← hqr, ← ZMod.natCast_mod]
  have hp5' : p % 5 ≠ 0 := by
    intro h
    have : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).1 this).symm
  obtain ⟨s1, s2, s3, s4⟩ := zmod5_sq_facts_aux
  have hc : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases hc with h | h | h | h <;> rw [h] <;> norm_num <;> first | exact s1 | exact s2 | exact s3 | exact s4 | decide

