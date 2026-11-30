-- Prove2me | solution 1 for BookProof.HermiteBand.isBand2_weylProd
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T09:35:21.406114+00:00
-- url     : https://prove2.me/submissions/696bcaa3-9f5c-485f-aec3-11823f096509

-- Generated from ChapterHermiteBandCalculus.lean — solution of BookProof.HermiteBand.isBand2_weylProd
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Theorems.hex_42.hex_d0.Thm_BookProof_HermiteBand_Band_add
import Theorems.hex_cd.hex_7c.Thm_BookProof_HermiteBand_Band_smul
import Theorems.hex_b7.hex_db.Thm_BookProof_HermiteBand_Band_comp
import Theorems.hex_76.hex_fd.Thm_BookProof_HermiteBand_IsBand1_add
import Theorems.hex_be.hex_b3.Thm_BookProof_HermiteBand_IsBand2_add
import Theorems.hex_e1.hex_0f.Thm_BookProof_HermiteBand_IsBand1_smul
import Theorems.hex_b8.hex_c3.Thm_BookProof_HermiteBand_IsBand2_smul
import Theorems.hex_eb.hex_0d.Thm_BookProof_HermiteBand_IsBand1_comp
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
theorem solution {S T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hS : IsBand1 S) (hT : IsBand1 T) :
    IsBand2 (BookProof.YangMillsHermite.weylProd S T) := by

  rw [BookProof.YangMillsHermite.weylProd]
  exact IsBand2.smul _ ((hS.comp hT).add (hT.comp hS))
