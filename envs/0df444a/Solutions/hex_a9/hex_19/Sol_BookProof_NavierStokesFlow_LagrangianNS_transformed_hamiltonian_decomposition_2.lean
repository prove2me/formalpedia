-- Prove2me | solution 2 for BookProof.NavierStokesFlow.LagrangianNS.transformed_hamiltonian_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:07.298485+00:00
-- url     : https://prove2.me/submissions/4af35097-a659-49a3-b454-01d004158ec6

-- Generated from ChapterNavierStokesFlow.lean — theorem BookProof.NavierStokesFlow.LagrangianNS.transformed_hamiltonian_decomposition
import Mathlib
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianNS


open scoped BigOperators Matrix Kronecker ComplexOrder TensorProduct

variable {n : ℕ} (L : LagrangianNS n)
theorem solution :
    L.hFull = L.kinetic + L.viscous + L.drift + L.C := by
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
  | (try unfold L.hFull; try unfold L.kinetic; try unfold L.viscous; first | rfl | ring | abel | norm_num | simp_all | grind)
