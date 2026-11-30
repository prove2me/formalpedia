-- Prove2me | solution 1 for BookProof.SqSumOuterFamily.SqFamily.secExt_commForm_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T23:27:01.54701+00:00
-- url     : https://prove2.me/submissions/80673998-00ec-49fd-a10f-eae6f829db05

-- Generated from ChapterSqSumOuterFamily.lean — solution of BookProof.SqSumOuterFamily.SqFamily.secExt_commForm_le
import Mathlib
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Theorems.hex_83.hex_aa.Thm_BookProof_SqSumOuterFamily_SqFamily_secData_commForm_le
import Theorems.hex_70.hex_0d.Thm_BookProof_QgOuterFockCoreFL_CoreData_ext_commForm_le
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.SqSumOuterFamily
open BookProof.SqSumOuterFamily.SqFamily




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL

noncomputable section

variable (dim : ℕ → ℕ)
variable (F : SqFamily)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (u : (harmFried (F.dim n)).dom) :
    |commForm (F.secExt n) (harmFried (F.dim n)).op u|
      ≤ F.flc * quadForm (harmFried (F.dim n)).op u := (F.secData n).ext_commForm_le (F.secData_commForm_le n) u
