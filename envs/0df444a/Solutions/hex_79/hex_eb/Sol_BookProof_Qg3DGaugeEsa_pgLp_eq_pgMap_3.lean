-- Prove2me | solution 3 for BookProof.Qg3DGaugeEsa.pgLp_eq_pgMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:36.888162+00:00
-- url     : https://prove2.me/submissions/9de3fc9c-972e-4a21-9da6-fb9cfdb38505

-- Generated from ChapterQg3DGaugeEsa.lean — theorem BookProof.Qg3DGaugeEsa.pgLp_eq_pgMap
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
theorem solution (p : MvPolynomial (Fin 84) ℂ) : pgLp p = pgMap (d := 84) p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
