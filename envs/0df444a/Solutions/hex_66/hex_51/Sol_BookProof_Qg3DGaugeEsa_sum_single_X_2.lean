-- Prove2me | solution 2 for BookProof.Qg3DGaugeEsa.sum_single_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:51.37805+00:00
-- url     : https://prove2.me/submissions/b753390e-d2a2-4278-aed0-42ab9fd1e0bf

-- Generated from ChapterQg3DGaugeEsa.lean — theorem BookProof.Qg3DGaugeEsa.sum_single_X
import Mathlib
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
open BookProof.Qg3DGaugeEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section
theorem solution (c : Fin 84) :
    ∑ i : Fin 84, ((if i = c then (1 : ℝ) else 0 : ℝ) : ℂ) • (X i : MvPolynomial (Fin 84) ℂ)
      = X c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
