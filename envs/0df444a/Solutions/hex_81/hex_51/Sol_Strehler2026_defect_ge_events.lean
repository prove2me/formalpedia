-- Prove2me | solution 1 for Strehler2026.defect_ge_events
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:12:25.081843+00:00
-- url     : https://prove2.me/submissions/45fac9a3-b13e-435f-948c-cb4efee33618

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

lemma cross_eq' (A B : Multiset ℕ) : cross A B = (A.map fun u : ℕ => (B.map fun v : ℕ => Int.sign ((u : ℤ) - (v : ℤ))).sum).sum := by
  simp [cross, Multiset.map_map]

lemma cross_add_right' (A B C : Multiset ℕ) : cross A (B + C) = cross A B + cross A C := by
  simp only [cross_eq', Multiset.map_add, Multiset.sum_add, ← Multiset.sum_map_add]

lemma cross_add_left' (A B C : Multiset ℕ) : cross (A + B) C = cross A C + cross B C := by
  simp only [cross_eq', Multiset.map_add, Multiset.sum_add]

lemma sumSgn_append_diff (pre X Y : Position) (h : X.sum = Y.sum) :
    sumSgn (pre ++ X) - sumSgn (pre ++ Y) = sumSgn X - sumSgn Y := by
  induction pre with
  | nil => simp
  | cons P pre ih =>
    simp only [List.cons_append, sumSgn, List.sum_append, h]
    linarith

lemma cross_pair (a b c d : ℕ) : cross {a, b} {c, d} =
    Int.sign ((a:ℤ) - c) + Int.sign ((a:ℤ) - d) + Int.sign ((b:ℤ) - c) + Int.sign ((b:ℤ) - d) := by
  simp [cross_eq']; ring

lemma sign_ite (a b : ℕ) : Int.sign ((a:ℤ) - b) = if a < b then -1 else if a = b then 0 else 1 := by
  split_ifs with h1 h2
  · rw [Int.sign_eq_neg_one_iff_neg]; omega
  · subst h2; simp
  · rw [Int.sign_eq_one_iff_pos]; omega

lemma psi_diff (pre post : Position) (x y z w : ℕ) :
    Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
      Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) =
    ((2 * Int.sign ((y:ℤ) - x) + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w)
      + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) / 2 := by
  have hsum : (({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post).sum =
      (({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post).sum := by
    simp only [List.sum_cons, Multiset.insert_eq_cons]
    rw [← add_assoc, ← add_assoc]; congr 1
    simp only [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
  have key := sumSgn_append_diff pre _ _ hsum
  unfold Psi
  rw [← sub_div]
  congr 1
  rw [← Int.cast_sub, key]
  congr 1
  simp only [sumSgn, List.sum_cons, cross_add_right']
  have e1 : cross {y, z} post.sum + cross {x, w} post.sum = cross {x, z} post.sum + cross {y, w} post.sum := by
    rw [← cross_add_left', ← cross_add_left']; congr 1
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
  rw [cross_pair, cross_pair]
  have : Int.sign ((x:ℤ) - y) = - Int.sign ((y:ℤ) - x) := by
    rw [← Int.sign_neg]; ring_nf
  rw [this]
  linarith

lemma bracket_lam (x y o : ℕ) (hyx : y < x) :
    ((Int.sign ((y:ℤ) - o) - Int.sign ((x:ℤ) - o) : ℤ) : ℚ) = 2 * lam x y o - 2 := by
  unfold lam
  rw [sign_ite, sign_ite]
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma bracket_lam' (x y o : ℕ) (hyx : y < x) :
    ((Int.sign ((o:ℤ) - x) - Int.sign ((o:ℤ) - y) : ℤ) : ℚ) = 2 * lam x y o - 2 := by
  unfold lam
  rw [sign_ite, sign_ite]
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma bracket_nonneg (x y o : ℕ) (hxy : x < y) :
    (0 : ℤ) ≤ Int.sign ((y:ℤ) - o) - Int.sign ((x:ℤ) - o) := by
  rw [sign_ite, sign_ite]
  split_ifs <;> omega

lemma bracket_nonneg' (x y o : ℕ) (hxy : x < y) :
    (0 : ℤ) ≤ Int.sign ((o:ℤ) - x) - Int.sign ((o:ℤ) - y) := by
  rw [sign_ite, sign_ite]
  split_ifs <;> omega

end Strehler2026

namespace Strehler2026

lemma isHom_pair (a b : ℕ) : IsHom ({a, b} : Multiset ℕ) ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    have ha : a ∈ ({c, c} : Multiset ℕ) := by rw [← hc]; simp
    have hb : b ∈ ({c, c} : Multiset ℕ) := by rw [← hc]; simp
    simp at ha hb; omega
  · rintro rfl; exact ⟨a, rfl⟩

lemma ind_le_lam (x y o : ℕ) (hyx : y < x) :
    ((if x = o then 1 else 0 : ℕ) : ℚ) + ((if y = o then 1 else 0 : ℕ) : ℚ) ≤ 2 * lam x y o := by
  unfold lam
  split_ifs <;> push_cast <;> (try norm_num) <;> omega

lemma events_le (x y z w : ℕ) : events {x, z} {y, w} {y, z} {x, w} ≤ 4 := by
  unfold events; split_ifs <;> omega

lemma events_eq (x y z w : ℕ) : (events {x, z} {y, w} {y, z} {x, w} : ℚ) =
    ((if x = z then 1 else 0 : ℕ) : ℚ) + ((if y = z then 1 else 0 : ℕ) : ℚ) +
    (((if x = w then 1 else 0 : ℕ) : ℚ) + ((if y = w then 1 else 0 : ℕ) : ℚ)) := by
  unfold events
  simp only [isHom_pair]
  push_cast
  split_ifs <;> norm_num

end Strehler2026

open Strehler2026 in
theorem solution (pre post : Position) (x y z w : ℕ) :
    (events {x, z} {y, w} {y, z} {x, w} : ℚ) / 2 ≤ 3 + (Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
  rw [psi_diff]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h1 := bracket_nonneg x y w hlt
    have h2 := bracket_nonneg' x y z hlt
    have h3 : Int.sign ((y:ℤ) - x) = 1 := by rw [Int.sign_eq_one_iff_pos]; omega
    rw [h3]
    have h4 : (2 : ℤ) ≤ 2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) := by linarith
    have h5 : (2 : ℚ) ≤ ((2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) := by exact_mod_cast h4
    have h6 : (events {x, z} {y, w} {y, z} {x, w} : ℚ) ≤ 4 := by exact_mod_cast events_le x y z w
    generalize ((2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) : ℤ) : ℚ) = A at h5 ⊢
    generalize (events {x, z} {y, w} {y, z} {x, w} : ℚ) = E at h6 ⊢
    linarith
  · subst heq
    have h6 : (events {x, z} {x, w} {x, z} {x, w} : ℚ) ≤ 4 := by exact_mod_cast events_le x x z w
    have h0 : (2 * Int.sign ((x:ℤ) - x) + Int.sign ((x:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - x) : ℤ) = 0 := by simp
    rw [h0]
    generalize (events {x, z} {x, w} {x, z} {x, w} : ℚ) = E at h6 ⊢
    push_cast
    linarith
  · have h1 := bracket_lam x y w hgt
    have h2 := bracket_lam' x y z hgt
    have h3 : Int.sign ((y:ℤ) - x) = -1 := by rw [Int.sign_eq_neg_one_iff_neg]; omega
    have hz := ind_le_lam x y z hgt
    have hw := ind_le_lam x y w hgt
    rw [events_eq]
    push_cast at h1 h2 hz hw ⊢
    rw [h3]; push_cast
    linarith
