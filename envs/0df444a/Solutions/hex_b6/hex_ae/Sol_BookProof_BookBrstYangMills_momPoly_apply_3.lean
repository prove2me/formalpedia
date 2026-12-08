-- Prove2me | solution 3 for BookProof.BookBrstYangMills.momPoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:41.712993+00:00
-- url     : https://prove2.me/submissions/71acb25a-7b93-46b4-b2c2-88b8f5b160d5

-- Generated from ChapterBookBrstYangMills.lean — theorem BookProof.BookBrstYangMills.momPoly_apply
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Mathlib
import Definitions.hex_2d.hex_ad.Def_ChapterBookBrstYangMills
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.BookBrstYangMills



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge

noncomputable section

variable {N : ℕ} (G : GaugeAlgebra N)
theorem solution (μ : Fin 4) (a : Fin N) (p : FieldPoly N) :
    momPoly μ a p = (-Complex.I) • (pderiv (μ, a) p) := by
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
  | (try unfold momPoly; try unfold Complex.I; try unfold pderiv; first | rfl | simp_all | ring | omega | grind | aesop)
