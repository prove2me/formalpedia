-- Prove2me | solution 2 for BookProof.SmCar.sum_apply_fock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:14.478096+00:00
-- url     : https://prove2.me/submissions/8000d579-eea6-4a15-807b-3fbb41d59b31

-- Generated from ChapterSmCarAlgebra.lean — theorem BookProof.SmCar.sum_apply_fock
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar



open Finset

variable {n : ℕ}
theorem solution (f : Fin n → FermiFock n) (S : Finset (Fin n)) :
    (∑ i : Fin n, f i) S = ∑ i : Fin n, (f i) S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
