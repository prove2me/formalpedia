-- Prove2me | solution 1 for BookProof.QgOuterFock.qgOuterN_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T14:50:27.265405+00:00
-- url     : https://prove2.me/submissions/6ef773a4-7cdf-4439-8631-5027e8c192e2

-- Generated from ChapterQgOuterFockEsa.lean — solution of BookProof.QgOuterFock.qgOuterN_esa
import Mathlib
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Theorems.hex_87.hex_74.Thm_BookProof_DirectSumEsa_dsOp_essentiallySelfAdjointOn
import Theorems.hex_31.hex_03.Thm_BookProof_QgHermiteOscillator_harmonicCore_essentiallySelfAdjoint
open BookProof.QgOuterFock




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.Qg3DGaugeEsa
open BookProof.QgHermiteOscillator
open BookProof.DirectSumEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {D : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution : EssentiallySelfAdjointOn qgOuterCore qgOuterN := dsOp_essentiallySelfAdjointOn _ fun _ => harmonicCore_essentiallySelfAdjoint
