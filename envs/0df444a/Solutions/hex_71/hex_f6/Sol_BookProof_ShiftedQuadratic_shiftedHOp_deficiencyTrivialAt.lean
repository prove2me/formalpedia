-- Prove2me | solution 1 for BookProof.ShiftedQuadratic.shiftedHOp_deficiencyTrivialAt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:41:13.879063+00:00
-- url     : https://prove2.me/submissions/1cc00f92-33ad-4007-bf42-c9416ac13be6

-- Generated from ChapterShiftedQuadraticEsa.lean — solution of BookProof.ShiftedQuadratic.shiftedHOp_deficiencyTrivialAt
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Theorems.hex_cf.hex_56.Thm_BookProof_ShiftedQuadratic_shiftedHOp_hermiteTLp
import Theorems.hex_f0.hex_a3.Thm_BookProof_HyperbolicQuadratic_deficiencyTrivialAt_of_diagonal
import Theorems.hex_f5.hex_6e.Thm_BookProof_ShiftedHermiteCore_hermiteTLp_mem_coreT
import Theorems.hex_02.hex_26.Thm_BookProof_ShiftedHermiteCore_hermiteTLp_total
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.ShiftedQuadratic




open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (c b b' : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) {z : ℂ}
    (hz : z.im ≠ 0) :
    DeficiencyTrivialAt (polyGaussCoreT (shiftVec c b) (boostVec c b'))
      (shiftedHOp (shiftVec c b) (boostVec c b') c b b') z :=
  deficiencyTrivialAt_of_diagonal (hermiteTLp (shiftVec c b) (boostVec c b'))
      (fun α => quadSymbol c α + shiftConst c b b') (hermiteTLp_total _ _) _
      (hermiteTLp_mem_coreT _ _) (fun α h => shiftedHOp_hermiteTLp c b b' hc α h) hz
