-- Prove2me | solution 1 for BookProof.FockSecondQuantization.toLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:43.775327+00:00
-- url     : https://prove2.me/submissions/7b077849-3f8a-4ece-9a97-583b7b1fdfeb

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
  rfl
