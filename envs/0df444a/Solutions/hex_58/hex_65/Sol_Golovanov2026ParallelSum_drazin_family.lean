-- Prove2me | solution 1 for Golovanov2026ParallelSum.drazin_family
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:08:44.14789+00:00
-- url     : https://prove2.me/submissions/cb1217af-c151-427c-8a71-f3469b79ad21

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution (x : ℂ) :
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1/2, 0; 0, x/2, 0; 0, 0, 0]
    let D : Matrix (Fin 3) (Fin 3) ℂ := !![0, 2 / x ^ 2, 0; 0, 2 / x, 0; 0, 0, 0]
    let G : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 2, 0, 0; 0, 0, 0]
    R * R = (x / 2) • R ∧ R * G * R = R ∧ G * R * G = G ∧
      (x ≠ 0 → R * D = D * R ∧ D * R * D = D ∧ R * R * D = R) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
  all_goals (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring)


