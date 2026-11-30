-- Prove2me | solution 1 for BookProof.QgOuterFockInteractionFL.torsionVec_self
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:42:59.269194+00:00
-- url     : https://prove2.me/submissions/15aa106c-9478-4fec-b56d-33098c3b892d

-- Generated from ChapterQgOuterFockInteractionFL.lean — solution of BookProof.QgOuterFockInteractionFL.torsionVec_self
import Mathlib
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Theorems.hex_32.hex_cd.Thm_BookProof_QgOuterFockInteractionFL_torsionIdx1_ne_torsionIdx2
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
open BookProof.QgOuterFockInteractionFL




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open BookProof.Qg3DGaugeEsa

noncomputable section

variable (F : QgFamily)

set_option maxHeartbeats 1000000 in
theorem solution {m : Fin 64} (hm : torsionMu m ≠ torsionNu m) :
    torsionVec m (torsionIdx1 m) = 1 := by

  rw [torsionVec, if_pos rfl, if_neg (torsionIdx1_ne_torsionIdx2 hm)]
  norm_num
