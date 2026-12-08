-- Prove2me | solution 2 for BookProof.FockSecondQuantization.toLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:24.512954+00:00
-- url     : https://prove2.me/submissions/62e82e0d-4bbc-4e96-965c-ebef96745c0c

-- Generated from ChapterFockSecondQuantization.lean — theorem BookProof.FockSecondQuantization.toLp_apply
import Mathlib
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization







open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension
open BookProof.HashimotoShiftInvert

noncomputable section
theorem solution (u : FockAlg) (α : Conf) : ((toLp u : Fock) : Conf → ℂ) α = u α := by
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
  | (try unfold Conf; first | rfl | simp_all | ring | omega | grind | aesop)
