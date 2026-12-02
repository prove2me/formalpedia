-- Prove2me | solution 1 for BookProof.SmFockEsa.smSecMomIdx_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:31:27.414104+00:00
-- url     : https://prove2.me/submissions/4cf7aa9a-36c1-4022-a475-7363ac460f7c

import Definitions.hex_d3.hex_de.Def_ChapterSmFockEsa
import Mathlib

set_option autoImplicit false
noncomputable section

open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.SmOuterFock BookProof.SmFockEsa

private theorem scout_smMomCoord_injective : Function.Injective smMomCoord := by
  intro x y h
  rcases x with x | x | x | x <;> rcases y with y | y | y | y
  all_goals
    simp only [smMomCoord, smG, smW, smB, smPhi] at h
    have hh := smIdx.injective h
    simp_all

theorem solution (n : ℕ) : Function.Injective (smSecMomIdx n) := by
  intro x y h
  apply (smMomFinN n).symm.injective
  unfold smSecMomIdx scoord at h
  have hp := finProdFinEquiv.injective h
  have hp1 := congrArg (fun p : Fin n × Fin 163 => p.1) hp
  have hp2 := congrArg (fun p : Fin n × Fin 163 => p.2) hp
  exact Prod.ext hp1 (scout_smMomCoord_injective hp2)
