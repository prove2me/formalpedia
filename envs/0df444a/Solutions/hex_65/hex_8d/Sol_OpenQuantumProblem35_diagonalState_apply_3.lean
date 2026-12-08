-- Prove2me | solution 3 for OpenQuantumProblem35.diagonalState_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:29.113822+00:00
-- url     : https://prove2.me/submissions/58f4274e-6364-4805-8da7-9f8330bc2e56

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (x : Config n d) :
    diagonalState n d x = if IsConstantConfig x then uniformCoeff d else 0 := by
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
  | (try unfold diagonalState; try unfold IsConstantConfig; try unfold uniformCoeff; first | rfl | simp_all | ring | omega | grind | aesop)
