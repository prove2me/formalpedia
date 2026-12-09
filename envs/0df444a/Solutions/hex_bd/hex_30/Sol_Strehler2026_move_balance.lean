-- Prove2me | solution 1 for Strehler2026.move_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:11:02.268403+00:00
-- url     : https://prove2.me/submissions/a309ee57-a78a-45ed-ab30-f57042b3c2e4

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

open Strehler2026 in
theorem solution (pre post : Position) (x y z w : ℕ) :
    (y < x → Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) = -3 + lam x y z + lam x y w) ∧
    (x < y → 1 ≤ Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
  rw [psi_diff]
  constructor
  · intro hyx
    have h1 := bracket_lam x y w hyx
    have h2 := bracket_lam' x y z hyx
    have h3 : Int.sign ((y:ℤ) - x) = -1 := by rw [Int.sign_eq_neg_one_iff_neg]; omega
    push_cast at h1 h2 ⊢
    rw [h3]; push_cast
    linarith
  · intro hxy
    have h1 := bracket_nonneg x y w hxy
    have h2 := bracket_nonneg' x y z hxy
    have h3 : Int.sign ((y:ℤ) - x) = 1 := by rw [Int.sign_eq_one_iff_pos]; omega
    rw [h3]
    have h4 : (2 : ℤ) ≤ 2 * 1 + Int.sign ((y:ℤ) - w) - Int.sign ((x:ℤ) - w) + Int.sign ((z:ℤ) - x) - Int.sign ((z:ℤ) - y) := by linarith
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    exact_mod_cast h4
