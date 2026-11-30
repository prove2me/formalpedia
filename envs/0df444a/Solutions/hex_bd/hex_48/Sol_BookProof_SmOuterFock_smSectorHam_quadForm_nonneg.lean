-- Prove2me | solution 1 for BookProof.SmOuterFock.smSectorHam_quadForm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-03T22:50:44.561653+00:00
-- url     : https://prove2.me/submissions/07b72c1d-b008-4e32-93c9-361424ee712a

-- Generated from ChapterSmOuterFock.lean — solution of BookProof.SmOuterFock.smSectorHam_quadForm_nonneg
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Theorems.hex_d2.hex_b4.Thm_BookProof_SmOuterFock_smSecPi_symmetricOn
import Theorems.hex_89.hex_ce.Thm_BookProof_SmOuterFock_smSecField_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.SmOuterFock




open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.YangMillsFriedrichs

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) (n : ℕ)
    (x : polyGaussCore (d := n * 163)) : 0 ≤ quadForm (smSectorHam P n) x := weylOpDom_quadForm_nonneg (smSecPi_symmetricOn n) (smSecField_symmetricOn P n) x
