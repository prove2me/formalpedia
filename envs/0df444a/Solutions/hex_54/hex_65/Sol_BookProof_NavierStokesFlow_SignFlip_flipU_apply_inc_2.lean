-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignFlip.flipU_apply_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:32.539523+00:00
-- url     : https://prove2.me/submissions/c660f9c9-1490-4c0b-84c7-753e22b70de8

-- Generated from ChapterNavierStokesSignFlip.lean — theorem BookProof.NavierStokesFlow.SignFlip.flipU_apply_inc
import Mathlib
import Definitions.hex_1d.hex_1e.Def_ChapterNavierStokesSignFlip
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignFlip


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian AffineFiber

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable {ι : Type*}
theorem solution (p : ι → ℕ) (x : L2I ι) : flipU p x = flipMap p x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
