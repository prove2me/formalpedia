-- Prove2me | solution 1 for PvsNP.low_weight_characters_le_anchors
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:06:44.187577+00:00
-- url     : https://prove2.me/submissions/f9767c57-a699-4c40-999a-7a1de09753df

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false

private theorem sign_products_cancel {Position : Type*} [DecidableEq Position]
    (value : Position → ℚ) (square : ∀ p, value p * value p = 1)
    (s t : Finset Position) :
    (∏ p ∈ s, value p) * (∏ p ∈ t, value p) = ∏ p ∈ (s \ t) ∪ (t \ s), value p := by
  have splitS : (∏ p ∈ s, value p) = (∏ p ∈ s \ t, value p) * (∏ p ∈ s ∩ t, value p) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have splitT : (∏ p ∈ t, value p) = (∏ p ∈ t \ s, value p) * (∏ p ∈ s ∩ t, value p) := by
    rw [Finset.inter_comm s t, ← Finset.prod_union (Finset.disjoint_sdiff_inter t s),
      Finset.sdiff_union_inter]
  have disjoint : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro p inLeft inRight
    exact (Finset.mem_sdiff.mp inLeft).2 (Finset.mem_sdiff.mp inRight).1
  have cancel : (∏ p ∈ s ∩ t, value p) * (∏ p ∈ s ∩ t, value p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [square, Finset.prod_const_one]
  rw [splitS, splitT, Finset.prod_union disjoint]
  calc
    _ = ((∏ p ∈ s \ t, value p) * (∏ p ∈ t \ s, value p)) *
        ((∏ p ∈ s ∩ t, value p) * (∏ p ∈ s ∩ t, value p)) := by ac_rfl
    _ = _ := by rw [cancel, mul_one]

theorem solution {Position Sample : Type*}
    [Fintype Position] [Fintype Sample] [Nonempty Sample] (radius : ℕ)
    (value : Sample → Position → ℚ) (sign : ∀ a p, value a p * value a p = 1)
    (balance : ∀ s : Finset Position, s.Nonempty → s.card ≤ 2 * radius →
      (∑ a : Sample, ∏ p ∈ s, value a p) = 0) :
    Nat.card {s : Finset Position // s.card ≤ radius} ≤ Fintype.card Sample := by
  classical
  let Index := {s : Finset Position // s.card ≤ radius}
  let char (i : Index) (a : Sample) : ℚ := ∏ p ∈ i.val, value a p
  have products (i j : Index) :
      (∑ a : Sample, char j a * char i a) = if j = i then (Fintype.card Sample : ℚ) else 0 := by
    by_cases same : j = i
    · subst j
      simp only [char, ← Finset.prod_mul_distrib, sign, Finset.prod_const_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ite_true]
    · let s := (j.val \ i.val) ∪ (i.val \ j.val)
      have nonempty : s.Nonempty := by
        by_contra empty
        apply same
        apply Subtype.ext
        apply Finset.ext
        intro p
        constructor
        · intro inJ
          by_contra notI
          exact empty ⟨p, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inJ, notI⟩)⟩
        · intro inI
          by_contra notJ
          exact empty ⟨p, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inI, notJ⟩)⟩
      have small : s.card ≤ 2 * radius := by
        calc
          _ ≤ (j.val \ i.val).card + (i.val \ j.val).card := Finset.card_union_le _ _
          _ ≤ j.val.card + i.val.card := Nat.add_le_add
            (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset)
          _ ≤ radius + radius := Nat.add_le_add j.property i.property
          _ = _ := (two_mul radius).symm
      simp only [char, sign_products_cancel (value _) (sign _), if_neg same]
      exact balance s nonempty small
  have independent : LinearIndependent ℚ char := by
    refine linearIndependent_iff'.mpr ?_
    intro indices c combination i inside
    have zero (a : Sample) : (∑ j ∈ indices, c j * char j a) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun combination a
    have isolated : c i * (Fintype.card Sample : ℚ) = 0 := calc
      _ = ∑ j ∈ indices, c j * (∑ a : Sample, char j a * char i a) := by
        symm
        rw [Finset.sum_eq_single_of_mem i inside]
        · rw [products, if_pos rfl]
        · intro j _ different
          rw [products, if_neg different, mul_zero]
      _ = ∑ a : Sample, (∑ j ∈ indices, c j * char j a) * char i a := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp only [zero, zero_mul, Finset.sum_const_zero]
    have cardNonzero : (Fintype.card Sample : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp isolated).resolve_right cardNonzero
  have bound := independent.fintype_card_le_finrank
  simpa only [Nat.card_eq_fintype_card, Module.finrank_pi, Index] using bound
