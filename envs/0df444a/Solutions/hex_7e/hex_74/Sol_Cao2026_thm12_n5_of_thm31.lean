-- Prove2me | solution 1 for Cao2026.thm12_n5_of_thm31
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:10:01.756589+00:00
-- url     : https://prove2.me/submissions/1a96193b-a7e0-444f-9a92-429481fc8d39

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution
    (h31 : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (Λ : Fin 5 → ℝ), (∀ i j, 0 ≤ M i j) → M.IsSymm →
      M.charpoly = ∏ i, (X - C (Λ i)) → Antitone Λ → 0 ≤ Λ 0 + Λ 2 + Λ 3) :
    ∃ Λ : Fin 5 → ℝ, Λ ∈ RDIEP 5 ∧ Λ ∉ SNIEP 5 := by
  have spec : ∃ Λ : Fin 5 → ℝ, D5.charpoly = ∏ i, (X - C (Λ i)) ∧ Λ 0 = 1 ∧
      Λ 1 ∈ Set.Ioo (70 / 100) (71 / 100) ∧ Λ 2 ∈ Set.Ioo (-42 / 100) (-41 / 100) ∧
      Λ 3 ∈ Set.Ioo (-60 / 100) (-59 / 100) ∧ Λ 4 ∈ Set.Ioo (-70 / 100) (-69 / 100) ∧
      0 < Λ 1 + Λ 4 := by
    have hcp : D5.charpoly = C (1 / 65536 : ℝ) * ((X - 1) * Q5) := by
      rw [Matrix.charpoly, Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.sum_univ_zero, Matrix.det_fin_zero]
      simp [charmatrix_apply, D5, Q5, Fin.succAbove, Fin.lt_def, Matrix.submatrix]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one, eval_ofNat]
      ring
    have hc : Continuous fun x => Q5.eval x := Q5.continuous
    have ev : ∀ x : ℝ, Q5.eval x = 65536 * x ^ 4 + 65536 * x ^ 3 - 16640 * x ^ 2 - 32704 * x - 7973 := by
      intro x; simp [Q5]
    have up : ∀ a b : ℝ, a ≤ b → Q5.eval a < 0 → 0 < Q5.eval b → ∃ l ∈ Set.Ioo a b, Q5.eval l = 0 := by
      intro a b hab ha hb
      obtain ⟨l, hl, h⟩ := intermediate_value_Ioo hab hc.continuousOn ⟨ha, hb⟩
      exact ⟨l, hl, h⟩
    have dn : ∀ a b : ℝ, a ≤ b → 0 < Q5.eval a → Q5.eval b < 0 → ∃ l ∈ Set.Ioo a b, Q5.eval l = 0 := by
      intro a b hab ha hb
      obtain ⟨l, hl, h⟩ := intermediate_value_Ioo' hab hc.continuousOn ⟨hb, ha⟩
      exact ⟨l, hl, h⟩
    obtain ⟨l2, h2, e2⟩ := up (70/100) (71/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
    obtain ⟨l3, h3, e3⟩ := dn (-42/100) (-41/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
    obtain ⟨l4, h4, e4⟩ := up (-60/100) (-59/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
    obtain ⟨l5, h5, e5⟩ := dn (-70/100) (-69/100) (by norm_num) (by rw [ev]; norm_num) (by rw [ev]; norm_num)
    obtain ⟨h2a, h2b⟩ := h2
    obtain ⟨h3a, h3b⟩ := h3
    obtain ⟨h4a, h4b⟩ := h4
    obtain ⟨h5a, h5b⟩ := h5
    set p2 : ℝ[X] := C 65536 * ((X - C l2) * (X - C l3) * (X - C l4) * (X - C l5)) with hp2
    have hdiff : Q5 - p2 = C (65536 + 65536 * (l2 + l3 + l4 + l5)) * X ^ 3
        + C (-16640 - 65536 * (l2*l3 + l2*l4 + l2*l5 + l3*l4 + l3*l5 + l4*l5)) * X ^ 2
        + C (-32704 + 65536 * (l2*l3*l4 + l2*l3*l5 + l2*l4*l5 + l3*l4*l5)) * X
        + C (-7973 - 65536 * (l2*l3*l4*l5)) := by
      apply Polynomial.funext
      intro x
      simp only [hp2, Q5, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one, eval_ofNat]
      ring
    have hcard : ({l2, l3, l4, l5} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h <;> linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h | h <;> linarith
    have hQ : Q5 = p2 := by
      apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ({l2, l3, l4, l5} : Finset ℝ)
      · rw [hcard, hdiff]
        exact lt_of_le_of_lt Polynomial.degree_cubic_le (by norm_num)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [hp2, e2, e3, e4, e5]
    refine ⟨![1, l2, l3, l4, l5], ?_, rfl, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩, ?_⟩
    · rw [hcp, hQ, hp2, Fin.prod_univ_five]
      have h1 : (C (65536:ℝ)⁻¹) * C 65536 = 1 := by rw [← map_mul]; norm_num
      simp [Matrix.vecHead, Matrix.vecTail]
      linear_combination ((X - 1) * ((X - C l2) * (X - C l3) * (X - C l4) * (X - C l5))) * h1
    · show (0:ℝ) < l2 + l5
      linarith
  have hds : D5 ∈ doublyStochastic ℝ (Fin 5) := by
    rw [mem_doublyStochastic]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [D5] <;> norm_num
    · ext i; fin_cases i <;> simp [D5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    · ext j; fin_cases j <;> simp [D5, Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num
  obtain ⟨Λ, hcp, e0, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, -⟩ := spec
  have hanti : Antitone Λ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢ <;> linarith
  refine ⟨Λ, ⟨D5, hds, hcp⟩, ?_⟩
  rintro ⟨M, hnn, hsym, hM⟩
  have := h31 M Λ hnn hsym hM hanti
  linarith


