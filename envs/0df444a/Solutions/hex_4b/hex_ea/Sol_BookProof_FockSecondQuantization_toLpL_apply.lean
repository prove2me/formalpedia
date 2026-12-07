-- Prove2me | solution 1 for BookProof.FockSecondQuantization.toLpL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:43:58.079018+00:00
-- url     : https://prove2.me/submissions/3ff48a7c-9321-4734-b564-ff09fa2f93d6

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
  rfl
