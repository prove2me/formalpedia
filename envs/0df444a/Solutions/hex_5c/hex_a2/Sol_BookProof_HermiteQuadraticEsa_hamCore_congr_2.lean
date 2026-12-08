-- Prove2me | solution 2 for BookProof.HermiteQuadraticEsa.hamCore_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:53:18.24592+00:00
-- url     : https://prove2.me/submissions/ca54de99-637a-4f4b-8f64-db353c321f19

-- Generated from ChapterHermiteQuadraticEsa.lean — theorem BookProof.HermiteQuadraticEsa.hamCore_congr
import Mathlib
import Definitions.hex_b6.hex_5e.Def_ChapterHermiteQuadraticEsa
open BookProof.HermiteQuadraticEsa














open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}
theorem solution {U U' : Vd d → ℝ} (h : U = U') (hUc : Continuous U) (hUb : ExpBounded U)
    (hU'c : Continuous U') (hU'b : ExpBounded U') :
    hamCore U hUc hUb = hamCore U' hU'c hU'b := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
