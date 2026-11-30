-- Prove2me | solution 1 for LefebvreVariations.lagrange_weights_degree_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:05:19.704903+00:00
-- url     : https://prove2.me/submissions/6742bbc3-35d8-4095-986a-5c8586cce627

import Mathlib
import Definitions.hex_f7.hex_2e.Def_SAInterp_Res2_Interp

open Polynomial SAInterp.Res2

theorem solution :
    (omega 4 1 = 4 ∧ omega 4 2 = -6 ∧ omega 4 3 = 4 ∧ omega 4 4 = -1) ∧
    (∀ k : Fin 4,
      omega 4 (k.val + 1) = (lagrangeBasis (fun i : Fin 4 => (i.val : ℝ) + 1) k).eval 0) ∧
    (∀ p : ℝ[X], p.natDegree ≤ 3 →
      p.eval 0 = 4 * p.eval 1 - 6 * p.eval 2 + 4 * p.eval 3 - p.eval 4) := by
  have e1 : (Finset.Icc 1 4).erase 1 = {2, 3, 4} := by decide
  have e2 : (Finset.Icc 1 4).erase 2 = {1, 3, 4} := by decide
  have e3 : (Finset.Icc 1 4).erase 3 = {1, 2, 4} := by decide
  have e4 : (Finset.Icc 1 4).erase 4 = {1, 2, 3} := by decide
  have f0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have f1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have f2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have f3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  have w1 : omega 4 1 = 4 := by rw [omega, e1]; norm_num
  have w2 : omega 4 2 = -6 := by rw [omega, e2]; norm_num
  have w3 : omega 4 3 = 4 := by rw [omega, e3]; norm_num
  have w4 : omega 4 4 = -1 := by rw [omega, e4]; norm_num
  refine ⟨⟨w1, w2, w3, w4⟩, ?_, ?_⟩
  · intro k
    fin_cases k
    · change omega 4 1 = eval 0 (lagrangeBasis (fun i : Fin 4 => (i.val : ℝ) + 1) 0)
      rw [w1, lagrangeBasis, f0, eval_prod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]; norm_num
    · change omega 4 2 = eval 0 (lagrangeBasis (fun i : Fin 4 => (i.val : ℝ) + 1) 1)
      rw [w2, lagrangeBasis, f1, eval_prod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]; norm_num
    · change omega 4 3 = eval 0 (lagrangeBasis (fun i : Fin 4 => (i.val : ℝ) + 1) 2)
      rw [w3, lagrangeBasis, f2, eval_prod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]; norm_num
    · change omega 4 4 = eval 0 (lagrangeBasis (fun i : Fin 4 => (i.val : ℝ) + 1) 3)
      rw [w4, lagrangeBasis, f3, eval_prod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]; norm_num
  · intro p hp
    rw [p.as_sum_range' 4 (by omega)]
    simp [Finset.sum_range_succ]
    ring
