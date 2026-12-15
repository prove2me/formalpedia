-- Prove2me | solution 1 for Erdos195.second_step_old_pair_of_ne_level
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-12-15T04:48:54.808571+00:00
-- url     : https://prove2.me/submissions/bdc6abf6-71e7-4f1b-a02a-c07ec663aa2d

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace E195OldPair
open Erdos195

lemma two_pow_val_dvd (r : ℤ) : (2 : ℤ) ^ padicValInt 2 r ∣ r := by
  have := padicValInt_dvd (p := 2) r
  simpa using this

lemma le_val_of_dvd {d : ℤ} (hd : d ≠ 0) {n : ℕ} (h : (2 : ℤ) ^ n ∣ d) : n ≤ padicValInt 2 d := by
  have h' : ((2 : ℕ) : ℤ) ^ n ∣ d := by exact_mod_cast h
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) n d).1 h' with h0 | h0
  · exact absurd h0 hd
  · exact h0

lemma digit_eq_of_dvd {x y : ℤ} {j : ℕ} (h : (2 : ℤ) ^ (j + 1) ∣ y - x) :
    x / 2 ^ j % 2 = y / 2 ^ j % 2 := by
  obtain ⟨t, ht⟩ := h
  have hy : y = x + (2 * t) * 2 ^ j := by rw [pow_succ] at ht; linarith
  have h0 : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hy, Int.add_mul_ediv_right _ _ h0]
  omega

lemma mem_left_of_idxOf_lt {α : Type*} [BEq α] [LawfulBEq α]
    (T : List α) (w x y : α) (hy : y ∈ T)
    (hlt : (T ++ [w]).idxOf x < (T ++ [w]).idxOf y) : x ∈ T := by
  induction T with
  | nil => simp at hy
  | cons z zs ih =>
    by_cases hxz : z = x
    · subst hxz; exact List.mem_cons_self ..
    · by_cases hyz : z = y
      · subst hyz
        simp [List.idxOf_cons] at hlt
      · have hxb : (z == x) = false := beq_false_of_ne hxz
        have hyb : (z == y) = false := beq_false_of_ne hyz
        simp only [List.cons_append, List.idxOf_cons, hxb, hyb, cond_false] at hlt
        have hy' : y ∈ zs := by
          rcases List.mem_cons.mp hy with rfl | h
          · exact absurd rfl hyz
          · exact h
        exact List.mem_cons_of_mem z (ih hy' (by omega))

end E195OldPair

open Erdos195 E195OldPair

theorem solution (T : List ℤ) (a b x a' b' : ℤ)
    (hab : a ≠ b) (ha' : a' ∈ T ++ [3 * b - 2 * a]) (hb' : b' ∈ T ++ [3 * b - 2 * a])
    (hi' : (T ++ [3 * b - 2 * a]).idxOf a' < (T ++ [3 * b - 2 * a]).idxOf b')
    (hval : padicValInt 2 (b' - a') = padicValInt 2 ((2 * b - a) - x))
    (hmod : a' % 2 ^ padicValInt 2 (b' - a') = x % 2 ^ padicValInt 2 (b' - a'))
    (hbit : ¬ (bitOne b' (padicValInt 2 (b' - a')) ↔ bitOne (2 * b - a) (padicValInt 2 (b' - a'))))
    (hne_k : padicValInt 2 (b' - a') ≠ padicValInt 2 (b - a)) :
    a' ∈ T ∧ b' ∈ T := by
  have hbT : b' ∈ T := by
    by_contra hbnot
    have hbw : b' = 3 * b - 2 * a := by
      simpa [hbnot] using hb'
    subst hbw
    set j := padicValInt 2 (3 * b - 2 * a - a')
    have hd1 : (2 : ℤ) ^ j ∣ (3 * b - 2 * a) - a' := two_pow_val_dvd _
    have hd2 : (2 : ℤ) ^ j ∣ (2 * b - a) - x := by
      rw [hval]; exact two_pow_val_dvd _
    have hd3 : (2 : ℤ) ^ j ∣ a' - x := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hd_ba : (2 : ℤ) ^ j ∣ b - a := by
      have heq : b - a = ((3 * b - 2 * a) - a') + (a' - x) - ((2 * b - a) - x) := by ring
      rw [heq]
      exact (dvd_add hd1 hd3).sub hd2
    have hle : j ≤ padicValInt 2 (b - a) := le_val_of_dvd (sub_ne_zero.mpr hab.symm) hd_ba
    have hlt : j + 1 ≤ padicValInt 2 (b - a) := by omega
    have hd_succ : (2 : ℤ) ^ (j + 1) ∣ (3 * b - 2 * a) - (2 * b - a) := by
      have heq : (3 * b - 2 * a) - (2 * b - a) = b - a := by ring
      rw [heq]
      exact (pow_dvd_pow (2 : ℤ) hlt).trans (two_pow_val_dvd (b - a))
    have hdig := digit_eq_of_dvd hd_succ
    apply hbit
    unfold bitOne
    rw [hdig]
  exact ⟨mem_left_of_idxOf_lt T (3 * b - 2 * a) a' b' hbT hi', hbT⟩
