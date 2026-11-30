-- Prove2me | solution 1 for BookProof.SmHamiltonian.realCoeff_smMagG
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T15:02:45.102819+00:00
-- url     : https://prove2.me/submissions/7c0692d4-230f-421c-9754-899ca361659e

-- Generated from ChapterSmHamiltonian.lean — solution of BookProof.SmHamiltonian.realCoeff_smMagG
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Theorems.hex_ff.hex_64.Thm_BookProof_SmHamiltonian_RealCoeff_sub_prime
import Theorems.hex_4f.hex_82.Thm_BookProof_YangMillsHermite_RealCoeff_add
import Theorems.hex_fc.hex_74.Thm_BookProof_YangMillsHermite_RealCoeff_mul
import Theorems.hex_15.hex_4f.Thm_BookProof_YangMillsHermite_RealCoeff_smul
import Theorems.hex_1a.hex_9f.Thm_BookProof_YangMillsHermite_RealCoeff_sum
import Theorems.hex_5b.hex_18.Thm_BookProof_YangMillsHermite_realCoeff_X
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.SmHamiltonian




open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) (co : Fin 163 → Fin D) (a : Fin 8) (i : Fin 3) :
    RealCoeff (smMagG P co a i) := by

  refine RealCoeff.smul (RealCoeff.sum fun j _ => RealCoeff.sum fun k _ => RealCoeff.smul ?_)
  refine RealCoeff.add (RealCoeff.sub_prime (realCoeff_X _) (realCoeff_X _)) ?_
  exact RealCoeff.smul (RealCoeff.sum fun b _ => RealCoeff.sum fun d _ =>
    RealCoeff.smul ((realCoeff_X _).mul (realCoeff_X _)))
