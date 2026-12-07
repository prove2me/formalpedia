-- Prove2me | solution 1 for BookProof.NavierStokesFlow.LagrangianNS.transformed_hamiltonian_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:44.060889+00:00
-- url     : https://prove2.me/submissions/5f04a577-95b5-4f75-9984-1c24025c2fd2

-- Generated from ChapterNavierStokesFlow.lean — theorem BookProof.NavierStokesFlow.LagrangianNS.transformed_hamiltonian_decomposition
import Mathlib
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianNS


open scoped BigOperators Matrix Kronecker ComplexOrder TensorProduct

variable {n : ℕ} (L : LagrangianNS n)
theorem solution :
    L.hFull = L.kinetic + L.viscous + L.drift + L.C := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
