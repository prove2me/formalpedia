-- Prove2me | solution 2 for ActuarialValuation.wholeLifeFiniteInnovation_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:26.661732+00:00
-- url     : https://prove2.me/submissions/f0640f5c-b8b5-4aec-9c5c-8c5623fc5fe5

import Mathlib
import Definitions.hex_82.hex_05.Def_actuarial_wholeLifeFiniteInnovation
open ActuarialValuation
theorem solution (w rho : ℕ → ℝ) (k : ℕ) :
  wholeLifeFiniteInnovation w rho 0 k = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold wholeLifeFiniteInnovation; try unfold rho; first | rfl | simp_all | ring | omega | grind | aesop)
