-- Prove2me | solution 3 for BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:58.713127+00:00
-- url     : https://prove2.me/submissions/0bec8123-a65e-484e-bb70-7eaee4caed99

-- Generated from ChapterNavierStokesLagrangianEsa.lean — theorem BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_decomposition
import Mathlib
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterF7
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianEsa




open FullEsa

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : LagrangianFullData F)
theorem solution :
    L.hFull = L.kinetic + L.viscous + L.drift + L.constraintOp := by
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
