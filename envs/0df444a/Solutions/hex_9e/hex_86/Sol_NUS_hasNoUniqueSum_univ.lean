-- Prove2me | solution 1 for NUS.hasNoUniqueSum_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:15:13.089733+00:00
-- url     : https://prove2.me/submissions/927dc194-673b-43a5-963f-8acc3098c827

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Theorems.hex_36.hex_c3.Thm_NUS_multiset_pair_eq_pair

set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]
namespace NUS
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    HasNoUniqueSum (univ : Finset (ZMod p)) := by
  haveI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  rintro t ⟨hcard, -⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
  by_cases hab : b = a + 1
  · -- degenerate case: use `{b + 1, a - 1}`
    refine ⟨{b + 1, a - 1}, ⟨rfl, fun x _ => mem_univ x⟩, ?_, by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      ring⟩
    rw [Ne, multiset_pair_eq_pair]
    rintro (⟨hba, -⟩ | ⟨hbb, -⟩)
    · -- `b + 1 = a` together with `b = a + 1` forces `2 = 0`
      apply h2
      have : a + (1 + 1) = a + 0 := by
        rw [← add_assoc, ← hab, hba, add_zero]
      have h20 : (1 + 1 : ZMod p) = 0 := add_left_cancel this
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 0 := h20
    · -- `b + 1 = b` forces `1 = 0`
      exact h1 (add_left_cancel (show b + 1 = b + 0 by rw [add_zero]; exact hbb))
  · -- main case: use `{a + 1, b - 1}`
    refine ⟨{a + 1, b - 1}, ⟨rfl, fun x _ => mem_univ x⟩, ?_, by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      ring⟩
    rw [Ne, multiset_pair_eq_pair]
    rintro (⟨haa, -⟩ | ⟨hab', -⟩)
    · exact h1 (add_left_cancel (show a + 1 = a + 0 by rw [add_zero]; exact haa))
    · exact hab hab'.symm
end NUS
