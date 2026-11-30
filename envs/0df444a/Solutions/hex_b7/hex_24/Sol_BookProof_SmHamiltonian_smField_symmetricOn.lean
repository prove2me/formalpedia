-- Prove2me | solution 1 for BookProof.SmHamiltonian.smField_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:19:17.14598+00:00
-- url     : https://prove2.me/submissions/a51babfb-ce49-4d4f-8dd1-fa680cd77ebf

-- Generated from ChapterSmHamiltonian.lean — solution of BookProof.SmHamiltonian.smField_symmetricOn
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Theorems.hex_e9.hex_28.Thm_BookProof_SmHamiltonian_realCoeff_smFormPoly
import Theorems.hex_2e.hex_3c.Thm_BookProof_YangMillsHermite_CoreRep_symmetricOn_op
import Theorems.hex_ee.hex_e9.Thm_BookProof_YangMillsHermite_mulOp_polySym
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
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
theorem solution (P : SmParams) (r : Fin 49) :
    SymmetricOn (polyGaussCore (d := 163))
      ((polyGaussCore (d := 163)).subtype.comp (smField P r)) := (coreRepPoly 163).symmetricOn_op (mulOp_polySym (realCoeff_smFormPoly P _ _))
