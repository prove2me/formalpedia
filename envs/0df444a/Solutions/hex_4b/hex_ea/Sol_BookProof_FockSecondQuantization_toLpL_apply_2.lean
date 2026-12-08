-- Prove2me | solution 2 for BookProof.FockSecondQuantization.toLpL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:18.970105+00:00
-- url     : https://prove2.me/submissions/4c7c4565-25b1-4992-a24d-d6bc293f6750

-- Generated from ChapterFockSecondQuantization.lean — theorem BookProof.FockSecondQuantization.toLpL_apply
import Mathlib
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization







open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension
open BookProof.HashimotoShiftInvert

noncomputable section
theorem solution (u : FockAlg) : toLpL u = toLp u := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toLpL; try unfold toLp; first | rfl | simp_all | ring | omega | grind | aesop)
