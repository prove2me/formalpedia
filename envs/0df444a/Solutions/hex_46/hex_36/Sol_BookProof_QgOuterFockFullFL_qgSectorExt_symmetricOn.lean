-- Prove2me | solution 1 for BookProof.QgOuterFockFullFL.qgSectorExt_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T00:32:09.014388+00:00
-- url     : https://prove2.me/submissions/c36c9f52-a908-400b-9987-d4285880bbec

import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Theorems.hex_47.hex_f5.Thm_BookProof_QgOuterFockCoreFL_CoreData_ext_symmetricOn
import Theorems.hex_c7.hex_20.Thm_BookProof_QgOuterFock_sqSumOp_symmetricOn
-- Generated from ChapterQgOuterFockFullFL.lean — theorem BookProof.QgOuterFockFullFL.qgSectorExt_symmetricOn
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL
open BookProof.QgOuterFockFullFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open Filter Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]


theorem solution (n : ℕ) :
    SymmetricOn (harmFried (n * 84)).dom (qgSectorExt n) := by
  exact BookProof.QgOuterFockCoreFL.CoreData.ext_symmetricOn (qgSectorData n)
    (BookProof.QgOuterFock.sqSumOp_symmetricOn (qgKappaN n) (qgTorsionVecN n))

