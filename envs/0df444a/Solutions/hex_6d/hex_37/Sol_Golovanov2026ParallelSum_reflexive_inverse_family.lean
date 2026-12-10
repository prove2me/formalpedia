-- Prove2me | solution 1 for Golovanov2026ParallelSum.reflexive_inverse_family
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:08:45.457058+00:00
-- url     : https://prove2.me/submissions/4174e4f1-353a-411d-ab25-9c6a568c1886

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution (δ : ℂ) :
    let T : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1/2, 0; 0, 1, 0; 0, 0, 0]
    let S : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 2 - 2 * δ, δ, 0; 0, 0, 0]
    T * S * T = T ∧ S * T * S = S ∧ S * S = δ • S ∧
      (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - S).det = z ^ 2 * (z - δ)) ∧
      S *ᵥ ![1, 2, 0] = ![0, 2, 0] := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun z => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · simp [Matrix.det_fin_three]; ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring


