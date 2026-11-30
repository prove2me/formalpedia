-- Prove2me | solution 1 for BookProof.SmOuterFock.smSecField_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-03T22:50:36.64236+00:00
-- url     : https://prove2.me/submissions/01404625-5210-432c-8370-68da35c0a13f

-- Generated from ChapterSmOuterFock.lean — solution of BookProof.SmOuterFock.smSecField_symmetricOn
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Theorems.hex_e9.hex_28.Thm_BookProof_SmHamiltonian_realCoeff_smFormPoly
import Theorems.hex_2e.hex_3c.Thm_BookProof_YangMillsHermite_CoreRep_symmetricOn_op
import Theorems.hex_ee.hex_e9.Thm_BookProof_YangMillsHermite_mulOp_polySym
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.SmOuterFock




open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent
open BookProof.ChapterF7
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.YangMillsHermite

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) (n : ℕ) (r : Fin (n * 49)) :
    SymmetricOn (polyGaussCore (d := n * 163))
      ((polyGaussCore (d := n * 163)).subtype.comp (smSecField P n r)) := (coreRepPoly (n * 163)).symmetricOn_op (mulOp_polySym (realCoeff_smFormPoly P _ _))
