-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SecondQuant.fockOp_commDom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:58.192143+00:00
-- url     : https://prove2.me/submissions/69b2fabe-32bd-4d57-9f59-13a0e5e85e4f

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
  | (try unfold fockOp; try unfold commDom; first | rfl | ring | abel | norm_num | simp_all | grind)
