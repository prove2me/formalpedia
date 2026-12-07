-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.diagHop_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:57.101502+00:00
-- url     : https://prove2.me/submissions/0c69a7e3-63c0-4eb0-a702-97666fb64b47

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.diagHop_shift
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i : Fin 3) : (diagHop A c i).shift = shDiag i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
