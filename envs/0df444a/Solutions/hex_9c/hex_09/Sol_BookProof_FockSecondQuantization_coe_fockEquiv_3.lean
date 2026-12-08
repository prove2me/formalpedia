-- Prove2me | solution 3 for BookProof.FockSecondQuantization.coe_fockEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:41.178295+00:00
-- url     : https://prove2.me/submissions/0a1d765d-6799-4cde-9dfc-04fbbcb98d70

-- Generated from ChapterFockSecondQuantization.lean — theorem BookProof.FockSecondQuantization.coe_fockEquiv
import Mathlib
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization







open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension
open BookProof.HashimotoShiftInvert

noncomputable section
theorem solution (u : FockAlg) : ((fockEquiv u : lpFiniteModes Conf) : Fock)
    = toLp u := by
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
  | (try unfold Fock; try unfold toLp; first | rfl | simp_all | ring | omega | grind | aesop)
