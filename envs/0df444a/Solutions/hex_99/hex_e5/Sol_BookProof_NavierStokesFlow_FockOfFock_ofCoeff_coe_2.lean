-- Prove2me | solution 2 for BookProof.NavierStokesFlow.FockOfFock.ofCoeff_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:59.678591+00:00
-- url     : https://prove2.me/submissions/d03181ea-70db-4a4e-b7a4-db1368b7cf31

-- Generated from ChapterNavierStokesFockSpace.lean — theorem BookProof.NavierStokesFlow.FockOfFock.ofCoeff_coe
import Mathlib
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock








open FullEsa



variable {ι : Type*}
theorem solution (φ : ι → ℂ) (h : (Function.support φ).Finite) :
    (((ofCoeff φ h : lpFiniteModes ι) : lp (fun _ : ι => ℂ) 2) : ι → ℂ) = φ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
