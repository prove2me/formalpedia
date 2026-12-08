-- Prove2me | solution 4 for NewtonianLipschitz.dominantRowNumerator_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:12.143017+00:00
-- url     : https://prove2.me/submissions/d83432bb-fc37-482e-bb41-de7476e25650

module
public import Mathlib
public import Definitions.hex_bc.hex_a1.Def_NewtonianLipschitz_JacobianRows
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (u v : ℝ) :
    dominantRowNumerator u v = 2 - u ^ 2 - v ^ 2 + 3 * (u + v) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dominantRowNumerator; first | rfl | ring | abel | norm_num | simp_all | grind)
