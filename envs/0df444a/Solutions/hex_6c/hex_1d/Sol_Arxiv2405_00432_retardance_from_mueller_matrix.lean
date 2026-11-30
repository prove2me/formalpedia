-- Prove2me | solution 1 for Arxiv2405_00432.retardance_from_mueller_matrix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:21:13.579358+00:00
-- url     : https://prove2.me/submissions/fedd2de8-561e-48e9-a2ec-b1b578e42a9a

import Mathlib
import Definitions.hex_ae.hex_09.Def_Arxiv2405_00432_Basic

open Matrix
open Arxiv2405_00432
theorem solution (δ : ℝ) :
    retarderMueller δ 0 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, Real.cos δ, -Real.sin δ;
      0, 0, Real.sin δ, Real.cos δ] ∧
    (-(Real.pi / 2) < δ → δ < Real.pi / 2 →
      ∀ k : Fin 4, retardanceEst (retarderMueller δ 0) k = δ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [retarderMueller]
  · intro h1 h2 k
    fin_cases k <;>
      simp [retardanceEst, retarderMueller, ← Real.tan_eq_sin_div_cos, Real.arctan_tan h1 h2]


