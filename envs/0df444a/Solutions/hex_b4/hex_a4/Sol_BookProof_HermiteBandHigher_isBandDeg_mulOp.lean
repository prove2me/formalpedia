-- Prove2me | solution 1 for BookProof.HermiteBandHigher.isBandDeg_mulOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:59:18.821727+00:00
-- url     : https://prove2.me/submissions/a749940e-0ae8-4b41-9cf6-ecd443e9668d

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.isBandDeg_mulOp
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_3e.hex_c8.Thm_BookProof_HermiteBandHigher_IsBandR_le
import Theorems.hex_21.hex_84.Thm_BookProof_HermiteBandHigher_IsBandDeg_le
import Theorems.hex_d9.hex_35.Thm_BookProof_HermiteBandHigher_IsBandR_sum
import Theorems.hex_b3.hex_5b.Thm_BookProof_HermiteBandHigher_IsBandDeg_sum
import Theorems.hex_1d.hex_4e.Thm_BookProof_HermiteBandHigher_mulOp_sum
import Theorems.hex_4c.hex_e3.Thm_BookProof_HermiteBandHigher_isBandDeg_mulOp_monomial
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
open BookProof.ChapterF7

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (p : MvPolynomial (Fin d) ℂ) :
    IsBandDeg p.totalDegree (mulOp p) := by

  classical
  have hp : p = ∑ s ∈ p.support, (monomial s (coeff s p) : MvPolynomial (Fin d) ℂ) :=
    (MvPolynomial.support_sum_monomial_coeff p).symm
  rw [show mulOp p = ∑ s ∈ p.support, mulOp (monomial s (coeff s p)) by
    conv_lhs => rw [hp]
    rw [mulOp_sum]]
  refine IsBandDeg.sum _ _ fun s hs => ?_
  refine IsBandDeg.le ?_ (isBandDeg_mulOp_monomial s (coeff s p))
  exact MvPolynomial.le_totalDegree hs
