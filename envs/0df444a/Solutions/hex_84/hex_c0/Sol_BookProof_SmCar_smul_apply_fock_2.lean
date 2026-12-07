-- Prove2me | solution 2 for BookProof.SmCar.smul_apply_fock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:01.578117+00:00
-- url     : https://prove2.me/submissions/a70ef37f-d854-4ac3-8a54-a04a2b8fbc76

-- Generated from ChapterSmCarAlgebra.lean — theorem BookProof.SmCar.smul_apply_fock
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar



open Finset

variable {n : ℕ}
theorem solution (c : ℂ) (x : FermiFock n) (S : Finset (Fin n)) :
    (c • x) S = c * x S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
