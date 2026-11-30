-- Prove2me | solution 1 for BookProof.HermiteBandHigher.mulOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:10:39.173599+00:00
-- url     : https://prove2.me/submissions/19719565-c27b-49a3-84cd-ac1e55d2de5e

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.YangMillsHermite.mulOp_smul
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_b1.hex_5d.Def_ChapterF7
open BookProof.HermiteBandHigher




noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (c : ℂ) (f : MvPolynomial (Fin d) ℂ) : BookProof.YangMillsHermite.mulOp (c • f) = c • BookProof.YangMillsHermite.mulOp f := by

  refine LinearMap.ext fun p => ?_
  simp [BookProof.YangMillsHermite.mulOp]
