-- Prove2me | solution 1 for BookProof.QgOuterFockInteractionFL.qgInt_coupling_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-22T04:46:43.8016+00:00
-- url     : https://prove2.me/submissions/fc493da4-4c8e-4ad8-90e8-5e07964a0f09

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
import Mathlib
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.Qg3DGaugeEsa
open BookProof.QgOuterFock
open BookProof.QgOuterFockInteractionFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine

noncomputable section

variable (F : QgFamily)

theorem solution {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (r : (Fin n × Fin 64) ⊕ (Fin n × Fin 64)) (I J : Fin (n * 84)),
      partOf I ≠ partOf J ∧ qgIntVec lam n r I ≠ 0 ∧ qgIntVec lam n r J ≠ 0 := by
  set p0 : Fin n := ⟨0, by omega⟩ with hp0
  have hp1 : nextPart p0 ≠ p0 := by
    intro h
    have := congrArg Fin.val h
    rw [nextPart_val] at this
    simp [hp0] at this
    omega
  have hne : torsionIdx1 4 ≠ torsionIdx2 4 := by decide
  have tv1 : torsionVec 4 (torsionIdx1 4) = 1 := by simp [torsionVec, hne]
  refine ⟨Sum.inr (p0, 4), finProdFinEquiv (p0, torsionIdx1 4),
    finProdFinEquiv (nextPart p0, torsionIdx1 4), ?_, ?_, ?_⟩
  · simpa [partOf] using hp1.symm
  · simp [qgIntVec, qgCouplingVec, qgTorsionVecN, partOf, modeOf, hp1.symm, tv1, hlam]
  · simp [qgIntVec, qgCouplingVec, qgTorsionVecN, partOf, modeOf, hp1, tv1, hlam]
