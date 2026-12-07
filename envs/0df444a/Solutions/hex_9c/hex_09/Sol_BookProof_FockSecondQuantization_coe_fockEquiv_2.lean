-- Prove2me | solution 2 for BookProof.FockSecondQuantization.coe_fockEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:44.688093+00:00
-- url     : https://prove2.me/submissions/b08efb86-3ba3-4ffc-8208-204760858922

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
  rfl
