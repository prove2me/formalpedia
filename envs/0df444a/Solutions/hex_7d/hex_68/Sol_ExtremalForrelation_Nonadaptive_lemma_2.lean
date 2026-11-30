-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:51:15.223844+00:00
-- url     : https://prove2.me/submissions/adddef6f-efd3-4e80-bb2a-8fa53e77af00

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma2Aux
open ExtremalForrelation.Nonadaptive

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  rcases Nat.even_or_odd (a.val + b.val) with h | h
  · rw [h.neg_one_pow, (Nat.even_iff.mp h ▸ (by norm_num : Even 0) : Even ((a.val + b.val) % 2)).neg_one_pow]
  · rw [h.neg_one_pow, (Nat.odd_iff.mp h ▸ (by norm_num : Odd 1) : Odd ((a.val + b.val) % 2)).neg_one_pow]

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma char_sum {n : ℕ} (W : Submodule (ZMod 2) (V n)) (v : V n) :
    ∑ u : W, (-1 : ℝ) ^ (dot (u : V n) v).val =
      if v ∈ orth W then (Nat.card W : ℝ) else 0 := by
  split_ifs with hv
  · have : ∀ u : W, (-1 : ℝ) ^ (dot (u : V n) v).val = 1 := by
      intro u; rw [hv u u.2]; simp
    rw [Finset.sum_congr rfl (fun u _ => this u)]
    simp [Nat.card_eq_fintype_card]
  · have : ∃ u' ∈ W, dot u' v ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (fun x hx => hc x hx)
    obtain ⟨u', hu'W, hu'⟩ := this
    have h1 : dot u' v = 1 := by
      generalize dot u' v = z at hu'; fin_cases z
      · exact absurd rfl hu'
      · rfl
    set S := ∑ u : W, (-1 : ℝ) ^ (dot (u : V n) v).val
    have hS : S = -S := by
      calc S = ∑ u : W, (-1 : ℝ) ^ (dot ((u + ⟨u', hu'W⟩ : W) : V n) v).val :=
            (Fintype.sum_equiv (Equiv.addRight (⟨u', hu'W⟩ : W)) _ _ (fun _ => rfl)).symm
        _ = ∑ u : W, -((-1 : ℝ) ^ (dot (u : V n) v).val) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Submodule.coe_add, dot_add_left, neg_one_pow_add]
            simp [h1, ZMod.val_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

end ExtremalForrelation.Nonadaptive.Lemma2Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma2Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (W : Submodule (ZMod 2) (V n)) (c v : V n) :
    ∑ x ∈ Finset.univ.filter (fun x : V n =>
        (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk c),
      (-1 : ℝ) ^ (dot x v).val =
    if v ∈ orth W then (-1 : ℝ) ^ (dot c v).val * (Nat.card W : ℝ) else 0 := by
  have hre : ∑ x ∈ Finset.univ.filter (fun x : V n =>
        (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk c),
      (-1 : ℝ) ^ (dot x v).val = ∑ u : W, (-1 : ℝ) ^ (dot (c + (u : V n)) v).val := by
    refine Finset.sum_bij' (fun x hx => (⟨x + c, ?_⟩ : W)) (fun u _ => c + (u : V n)) ?_ ?_ ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← sub_eq_add', ← Submodule.Quotient.eq]; exact hx
    · intro a _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Submodule.Quotient.eq, sub_eq_add']
      have : c + (u : V n) + c = u := by
        rw [add_comm c, add_assoc, add_self', add_zero]
      rw [this]; exact u.2
    · intro x _
      simp only
      rw [add_comm x c, ← add_assoc, add_self', zero_add]
    · intro u _
      apply Subtype.ext
      simp only
      rw [add_comm c, add_assoc, add_self', add_zero]
    · intro x _
      simp only
      rw [add_comm x c, ← add_assoc, add_self', zero_add]
  rw [hre]
  simp_rw [dot_add_left, neg_one_pow_add]
  rw [← Finset.mul_sum, char_sum]
  split_ifs <;> simp
