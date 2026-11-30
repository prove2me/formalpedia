-- Prove2me | solution 1 for BookProof.HermiteBandHigher.isBandDeg1_annPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:54:57.990345+00:00
-- url     : https://prove2.me/submissions/8252d143-17a5-4961-94f3-7f1280d9155d

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.isBandDeg1_annPoly
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_12.hex_29.Thm_BookProof_HermiteBandHigher_IsBandR_isBandDeg
import Theorems.hex_1b.hex_66.Thm_BookProof_HermiteBandHigher_isBandR1_annPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteProductBasis

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (i : Fin d) : IsBandDeg 1 (annPoly i) := (isBandR1_annPoly i).isBandDeg
