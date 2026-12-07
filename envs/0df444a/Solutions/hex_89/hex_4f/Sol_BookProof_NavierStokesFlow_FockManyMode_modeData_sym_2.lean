-- Prove2me | solution 2 for BookProof.NavierStokesFlow.FockManyMode.modeData_sym
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:02.643896+00:00
-- url     : https://prove2.me/submissions/aee4edf8-b537-43e5-8f25-cddce22f4394

-- Generated from ChapterNavierStokesFockManyMode.lean — theorem BookProof.NavierStokesFlow.FockManyMode.modeData_sym
import Mathlib
import Definitions.hex_65.hex_6c.Def_ChapterNavierStokesFockManyMode
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockManyMode










open scoped ENNReal



open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian


variable {d : ℕ} {κ : Fin d → ℝ}
theorem solution (hκ : ∀ i, 0 ≤ κ i) (i : Fin d) :
    (modeData hκ i).sym = fockSym κ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
