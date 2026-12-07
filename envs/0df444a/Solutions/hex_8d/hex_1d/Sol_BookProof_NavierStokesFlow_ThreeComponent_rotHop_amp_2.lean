-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.rotHop_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:27.012467+00:00
-- url     : https://prove2.me/submissions/322e1f3c-96ee-464b-b3b8-ad17f2faaf2f

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.rotHop_amp
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (rotHop A c i k).amp = ampRot A i k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
