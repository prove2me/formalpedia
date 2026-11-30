-- Prove2me | solution 1 for BookProof.QgOuterFockFullFL.qgOuterFock_esa_farisLavine_full
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-18T20:32:49.972507+00:00
-- url     : https://prove2.me/submissions/7b287bde-0280-4c0b-8c39-473a78b576b6

-- Generated from ChapterQgOuterFockFullFL.lean — solution of BookProof.QgOuterFockFullFL.qgOuterFock_esa_farisLavine_full
import Mathlib
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Theorems.hex_ad.hex_f0.Thm_BookProof_QgOuterFockFullFL_qgFLc_nonneg
import Theorems.hex_46.hex_36.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_symmetricOn
import Theorems.hex_ae.hex_e3.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_core
import Theorems.hex_4f.hex_0b.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_rel
import Theorems.hex_f0.hex_d1.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_commForm_le
import Theorems.hex_e9.hex_67.Thm_BookProof_QgOuterFockFL_qgOuterFock_esa_farisLavine
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.QgOuterFockFullFL




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open Filter Topology
open BookProof.HermiteProductCore
open BookProof.QgOuterFock
open BookProof.QgOuterFockFL

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution :
    EssentiallySelfAdjointOn qgOuterFriedDom
        (dsFibOp (fun n : ℕ => harmFried (n * 84)) qgSectorExt qgFLK qgSectorExt_rel) ∧
      ∀ x : qgOuterCore, ∃ h : (x : BookProof.QgOuterFockFL.qgOuterFock) ∈ qgOuterFriedDom,
        dsFibOp (fun n : ℕ => harmFried (n * 84)) qgSectorExt qgFLK qgSectorExt_rel
            ⟨(x : BookProof.QgOuterFockFL.qgOuterFock), h⟩ = qgOuterHam x :=
  qgOuterFock_esa_farisLavine qgSectorExt qgSectorExt_symmetricOn qgSectorExt_core
      qgFLK qgFLc qgFLc_nonneg qgSectorExt_rel qgSectorExt_commForm_le
