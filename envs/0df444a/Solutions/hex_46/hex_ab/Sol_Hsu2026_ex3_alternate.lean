-- Prove2me | solution 1 for Hsu2026.ex3_alternate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:30:27.35606+00:00
-- url     : https://prove2.me/submissions/bbe4a462-6272-41a4-9066-4aafd09ff1f5

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

theorem solution (M : Mat 3) (hM : IsStochastic M)
    (hsupp : M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0) (k : ℕ) (l : Fin 3) :
    ¬ (0 < (M ^ k) 0 l ∧ 0 < (M ^ k) 1 l) := by
  obtain ⟨h00, h02, h11, h12, -⟩ := hsupp
  have r0 := hM.2 0
  have r1 := hM.2 1
  simp only [Fin.sum_univ_three] at r0 r1
  have h01 : M 0 1 = 1 := by linarith
  have h10 : M 1 0 = 1 := by linarith
  have step : ∀ (k : ℕ) (l : Fin 3), (M ^ (k + 1)) 0 l = (M ^ k) 1 l ∧
      (M ^ (k + 1)) 1 l = (M ^ k) 0 l := by
    intro k l
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    simp [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12]
  induction k generalizing l with
  | zero =>
    fin_cases l <;> simp [Matrix.one_apply]
  | succ k ih =>
    rw [(step k l).1, (step k l).2]
    exact fun ⟨a, b⟩ => ih l ⟨b, a⟩
