-- Prove2me | solution 1 for BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:59:17.787046+00:00
-- url     : https://prove2.me/submissions/0aed72c0-1671-4154-9be1-0d2b17d34eef

-- Generated from ChapterHermiteBandCalculusHigher.lean — solution of BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Theorems.hex_2c.hex_2c.Thm_BookProof_HermiteBandHigher_IsBandR_smul
import Theorems.hex_27.hex_46.Thm_BookProof_HermiteBandHigher_IsBandDeg_smul
import Theorems.hex_a9.hex_79.Thm_BookProof_HermiteBandHigher_mulOp_smul
import Theorems.hex_08.hex_05.Thm_BookProof_HermiteBandHigher_isBandDeg_mulOp_multiset
import Theorems.hex_af.hex_3b.Thm_BookProof_HermiteBandHigher_prod_toMultiset_X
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
theorem solution (s : Fin d →₀ ℕ) (c : ℂ) :
    IsBandDeg s.degree (mulOp (monomial s c : MvPolynomial (Fin d) ℂ)) := by

  classical
  have hmon : (monomial s c : MvPolynomial (Fin d) ℂ)
      = c • ((s.toMultiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))).prod) := by
    rw [prod_toMultiset_X, MvPolynomial.monomial_eq, smul_eq_C_mul]
  have hcard : Multiset.card s.toMultiset = s.degree := by
    rw [Finsupp.card_toMultiset]
    simp [Finsupp.degree, Finsupp.sum]
    first | rfl | done
  rw [hmon, mulOp_smul]
  exact IsBandDeg.smul c (hcard ▸ isBandDeg_mulOp_multiset s.toMultiset)
