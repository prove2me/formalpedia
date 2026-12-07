-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SecondQuant.fockOp_commDom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:59:19.643841+00:00
-- url     : https://prove2.me/submissions/a24c1053-a558-46dc-a110-44e0c6b5e3cd

-- Generated from ChapterNavierStokesFockFarisLavine.lean — theorem BookProof.NavierStokesFlow.SecondQuant.fockOp_commDom
import Mathlib
import Definitions.hex_ff.hex_05.Def_ChapterNavierStokesFockFarisLavine
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SecondQuant








open scoped ENNReal



open FarisLavineLift

variable {ι : Type*}
variable {S : ι → Type*} [∀ m, NormedAddCommGroup (S m)] [∀ m, InnerProductSpace ℂ (S m)]
variable {D : ∀ m, Submodule ℂ (S m)}
theorem solution (A B : ∀ m, D m →ₗ[ℂ] D m) :
    fockOp (fun m => commDom (A m) (B m)) = commDom (fockOp A) (fockOp B) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
