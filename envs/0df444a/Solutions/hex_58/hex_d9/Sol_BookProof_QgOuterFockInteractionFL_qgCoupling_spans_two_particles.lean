-- Prove2me | solution 1 for BookProof.QgOuterFockInteractionFL.qgCoupling_spans_two_particles
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:43:00.684071+00:00
-- url     : https://prove2.me/submissions/d0521d62-2db0-4f45-b010-150e11a0be27

-- Generated from ChapterQgOuterFockInteractionFL.lean — solution of BookProof.QgOuterFockInteractionFL.qgCoupling_spans_two_particles
import Mathlib
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Theorems.hex_a6.hex_3f.Thm_BookProof_QgOuterFockInteractionFL_torsionVec_self
import Theorems.hex_34.hex_76.Thm_BookProof_QgOuterFock_modeOf_pcoord
import Theorems.hex_7e.hex_8f.Thm_BookProof_QgOuterFock_partOf_pcoord
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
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
open BookProof.QgOuterFock

noncomputable section

variable (F : QgFamily)

set_option maxHeartbeats 1000000 in
theorem solution (lam : ℝ) {n : ℕ} (p : Fin n)
    (hp : nextPart p ≠ p) {m : Fin 64} (hm : torsionMu m ≠ torsionNu m) :
    qgIntVec lam n (Sum.inr (p, m)) (pcoord p (torsionIdx1 m)) = lam ∧
      qgIntVec lam n (Sum.inr (p, m)) (pcoord (nextPart p) (torsionIdx1 m)) = -lam := by

  have hone := torsionVec_self hm
  constructor
  · change lam * (qgTorsionVecN n (p, m) (pcoord p (torsionIdx1 m))
        - qgTorsionVecN n (nextPart p, m) (pcoord p (torsionIdx1 m))) = lam
    rw [qgTorsionVecN, qgTorsionVecN, partOf_pcoord, modeOf_pcoord, if_pos rfl,
      if_neg (fun h => hp h.symm), hone]
    ring
  · change lam * (qgTorsionVecN n (p, m) (pcoord (nextPart p) (torsionIdx1 m))
        - qgTorsionVecN n (nextPart p, m) (pcoord (nextPart p) (torsionIdx1 m))) = -lam
    rw [qgTorsionVecN, qgTorsionVecN, partOf_pcoord, modeOf_pcoord, if_pos rfl, if_neg hp,
      hone]
    ring
