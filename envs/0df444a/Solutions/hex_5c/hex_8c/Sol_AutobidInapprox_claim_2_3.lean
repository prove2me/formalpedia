-- Prove2me | solution 1 for AutobidInapprox.claim_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:10.075205+00:00
-- url     : https://prove2.me/submissions/bfb14b94-c2d9-4539-ae44-40c32dc4eb00

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

theorem fold_max_mul_aux {α : Type} (s : Finset α) (f : α → ℝ) (η : ℝ) (hη : 0 ≤ η) :
    s.fold max 0 (fun a => η * f a) = η * s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, mul_max_of_nonneg _ _ hη]

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : AutobidInapprox.Instance N S) (hI : I.Valid)
    (h0 : I.NoReserve) (η : ℝ) (hη : 0 < η) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsEquilibrium m x ↔ (I.scale η).IsEquilibrium m x := by
  obtain ⟨hr, hs⟩ := h0
  have hR : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hr j, hs i j]
  have hR' : ∀ i j, (I.scale η).effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, Instance.scale, hr j, hs i j]
  have hbid : ∀ i j, (I.scale η).bid m i j = η * I.bid m i j := by
    intro i j; simp [Instance.bid, Instance.scale]; ring
  have hho : ∀ i j, (I.scale η).highestOther m i j = η * I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    simp_rw [hbid]
    exact fold_max_mul_aux _ _ η hη.le
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, (I.scale η).price m i j = η * I.price m i j := by
    intro i j
    simp only [Instance.price, hR, hR', hho]
    rw [max_eq_right (mul_nonneg hη.le (hho0 i j)), max_eq_right (hho0 i j)]
  have htop : ∀ i j, (I.scale η).IsTopBid m i j ↔ I.IsTopBid m i j := by
    intro i j
    simp only [Instance.IsTopBid, hbid]
    constructor
    · intro h i'; exact le_of_mul_le_mul_left (h i') hη
    · intro h i'; exact mul_le_mul_of_nonneg_left (h i') hη.le
  have hval : ∀ i j, (I.scale η).val i j = η * I.val i j := fun _ _ => rfl
  have hM : (I.scale η).M = I.M := rfl
  have hsum : ∀ (g : N → S → ℝ) i, (∑ j, x i j * (η * g i j)) = η * ∑ j, x i j * g i j := by
    intro g i; rw [Finset.mul_sum]; congr 1; ext j; ring
  unfold Instance.IsEquilibrium
  simp only [hM, hR, hR', htop, hprice, hval, hsum, hbid, lt_self_iff_false, false_and, imp_false]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, h4, ?_, ?_⟩
    · intro i j hx; obtain ⟨a, b⟩ := h3 i j hx
      exact ⟨a, mul_nonneg hη.le b⟩
    · intro i; exact mul_le_mul_of_nonneg_left (h5 i) hη.le
    · intro i hi; rw [h6 i hi]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, h4, ?_, ?_⟩
    · intro i j hx; obtain ⟨a, b⟩ := h3 i j hx
      exact ⟨a, le_of_mul_le_mul_left (by simpa using b) hη⟩
    · intro i; exact le_of_mul_le_mul_left (h5 i) hη
    · intro i hi; exact mul_left_cancel₀ hη.ne' (h6 i hi)
