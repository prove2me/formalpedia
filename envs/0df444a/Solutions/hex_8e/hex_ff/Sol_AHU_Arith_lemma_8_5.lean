-- Prove2me | solution 1 for AHU.Arith.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T06:15:46.760939+00:00
-- url     : https://prove2.me/submissions/5a3d390a-eb1e-475b-853e-e7b364aed2fe

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat

open Matrix AHU.Arith

private theorem remPrev {R : Type*} [EuclideanDomain R] {a b : R} {j : ℕ}
    (h : remSeq a b (j + 1 + 1) ≠ 0) : remSeq a b (j + 1) ≠ 0 := by
  intro hz
  apply h
  show remSeq a b (j + 2) = 0
  rw [remSeq, if_pos hz]

private theorem stepVec {R : Type*} [EuclideanDomain R] (a b : R) (j : ℕ)
    (h : remSeq a b (j + 1) ≠ 0) :
    elemMat (remSeq a b j / remSeq a b (j + 1)) *ᵥ
      ![remSeq a b j, remSeq a b (j + 1)] =
        ![remSeq a b (j + 1), remSeq a b (j + 1 + 1)] := by
  have hm : remSeq a b j -
      (remSeq a b j / remSeq a b (j + 1)) * remSeq a b (j + 1) =
        remSeq a b (j + 1 + 1) := by
    change _ = remSeq a b (j + 2)
    rw [remSeq, if_neg h]
    exact (eq_sub_of_add_eq (EuclideanDomain.mod_add_div' _ _)).symm
  funext i
  fin_cases i
  · simp [elemMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [elemMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, neg_mul] using hm

theorem solution {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) :
    (∀ i j : ℕ, i < j → remSeq a₀ a₁ (j + 1) ≠ 0 →
      Rmat a₀ a₁ i j *ᵥ ![remSeq a₀ a₁ i, remSeq a₀ a₁ (i + 1)] =
        ![remSeq a₀ a₁ j, remSeq a₀ a₁ (j + 1)]) ∧
    (∀ j : ℕ, remSeq a₀ a₁ (j + 1) ≠ 0 →
      Rmat a₀ a₁ 0 j = !![bezX a₀ a₁ j, bezY a₀ a₁ j; bezX a₀ a₁ (j + 1), bezY a₀ a₁ (j + 1)]) := by
  constructor
  · have hv (i j : ℕ) (hle : i ≤ j) (hn : remSeq a₀ a₁ (j + 1) ≠ 0) :
        Rmat a₀ a₁ i j *ᵥ ![remSeq a₀ a₁ i, remSeq a₀ a₁ (i + 1)] =
          ![remSeq a₀ a₁ j, remSeq a₀ a₁ (j + 1)] := by
      induction j with
      | zero =>
        have hi : i = 0 := by omega
        subst i
        simp [Rmat]
      | succ j ih =>
        by_cases heq : i = j + 1
        · subst i
          simp [Rmat]
        · rw [Rmat, if_neg (by omega), ← Matrix.mulVec_mulVec, ih (by omega) (remPrev hn)]
          exact stepVec a₀ a₁ j (remPrev hn)
    exact fun i j hij hn => hv i j (Nat.le_of_lt hij) hn
  · intro j hn
    induction j with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Rmat, bezX, bezY]
    | succ j ih =>
      rw [Rmat, if_neg (by omega), ih (remPrev hn)]
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [elemMat, Matrix.mul_apply, Fin.sum_univ_two, bezX, bezY, sub_eq_add_neg, neg_mul]
