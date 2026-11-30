-- Prove2me | solution 1 for BookProof.HermiteBandHigher.mulOp_one
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:22:52.114323+00:00
-- url     : https://prove2.me/submissions/59e37cfb-25a5-49fc-8bf4-e14f00941028

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.YangMillsHermite.mulOp_one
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
theorem solution : BookProof.YangMillsHermite.mulOp (1 : MvPolynomial (Fin d) ℂ) = LinearMap.id := by

  refine LinearMap.ext fun p => ?_
  simp [BookProof.YangMillsHermite.mulOp]
