-- Prove2me | solution 2 for PvsNP.square_zero_binary_matrix_corrections_can_compose_to_an_invertible_correction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:18:20.995488+00:00
-- url     : https://prove2.me/submissions/412eede8-34a2-4a6c-9d67-47b46201a401

import Mathlib
theorem solution : ∃ a b : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (a - 1) * (a - 1) = 0 ∧ (b - 1) * (b - 1) = 0 ∧ (a * b - 1) ^ 3 = 1 := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
