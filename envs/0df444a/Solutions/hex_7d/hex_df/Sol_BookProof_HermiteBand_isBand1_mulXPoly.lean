-- Prove2me | solution 1 for BookProof.HermiteBand.isBand1_mulXPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T09:34:58.022702+00:00
-- url     : https://prove2.me/submissions/2951bac2-5f1e-4d76-8e5d-abbe84948ba5

-- Generated from ChapterHermiteBandCalculus.lean — solution of BookProof.HermiteBand.isBand1_mulXPoly
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Theorems.hex_42.hex_d0.Thm_BookProof_HermiteBand_Band_add
import Theorems.hex_76.hex_fd.Thm_BookProof_HermiteBand_IsBand1_add
import Theorems.hex_be.hex_b3.Thm_BookProof_HermiteBand_IsBand2_add
import Theorems.hex_5a.hex_b3.Thm_BookProof_HermiteBand_isBand1_crePoly
import Theorems.hex_d4.hex_24.Thm_BookProof_HermiteBand_isBand1_annPoly
import Theorems.hex_bd.hex_60.Thm_BookProof_HermiteBand_mulXPoly_eq
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteBand








noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis

variable {d : ℕ}

























open BookProof.NavierStokesFlow.DifferentialL2

set_option maxHeartbeats 1000000 in
theorem solution (i : Fin d) : IsBand1 (mulXPoly i) := by

  rw [mulXPoly_eq]
  exact (isBand1_crePoly i).add (isBand1_annPoly i)
