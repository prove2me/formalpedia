-- Prove2me | solution 1 for BookProof.HermiteBand.isBand1_foPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T09:34:56.18989+00:00
-- url     : https://prove2.me/submissions/373b6eab-a988-4fbd-b6d5-f6847ac51f6c

-- Generated from ChapterHermiteBandCalculus.lean — solution of BookProof.HermiteBand.isBand1_foPoly
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Theorems.hex_42.hex_d0.Thm_BookProof_HermiteBand_Band_add
import Theorems.hex_cd.hex_7c.Thm_BookProof_HermiteBand_Band_smul
import Theorems.hex_76.hex_fd.Thm_BookProof_HermiteBand_IsBand1_add
import Theorems.hex_be.hex_b3.Thm_BookProof_HermiteBand_IsBand2_add
import Theorems.hex_e1.hex_0f.Thm_BookProof_HermiteBand_IsBand1_smul
import Theorems.hex_b8.hex_c3.Thm_BookProof_HermiteBand_IsBand2_smul
import Theorems.hex_35.hex_9b.Thm_BookProof_HermiteBand_IsBand1_sum
import Theorems.hex_1d.hex_75.Thm_BookProof_HermiteBand_IsBand2_sum
import Theorems.hex_7d.hex_df.Thm_BookProof_HermiteBand_isBand1_mulXPoly
import Theorems.hex_35.hex_6b.Thm_BookProof_HermiteBand_isBand1_momPoly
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
theorem solution (b b' : Fin d → ℝ) : IsBand1 (BookProof.HermiteRelative.foPoly b b') := by

  rw [BookProof.HermiteRelative.foPoly]
  exact IsBand1.sum _ _ fun i _ =>
    ((isBand1_mulXPoly i).smul _).add ((isBand1_momPoly i).smul _)
