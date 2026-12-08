-- Prove2me | solution 3 for BookProof.NavierStokesFlow.ThreeComponent.diagHop_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:58.962799+00:00
-- url     : https://prove2.me/submissions/7ca31cdf-7931-4ae6-9a4b-441d3e19cc39

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.diagHop_shift
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i : Fin 3) : (diagHop A c i).shift = shDiag i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold diagHop; try unfold shift; try unfold shDiag; first | rfl | omega | ring | norm_num | simp_all | grind)
