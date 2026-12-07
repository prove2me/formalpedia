-- Prove2me | solution 2 for NewtonianLipschitz.stationaryCubic_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:56.625275+00:00
-- url     : https://prove2.me/submissions/e8288d0c-d8d5-4aab-a4ac-de7340f9bccf

module
public import Mathlib
public import Definitions.hex_1a.hex_f9.Def_NewtonianLipschitz_CubicCandidate
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (t : ℝ) :
    stationaryCubic t = 2 * t ^ 3 - 8 * t ^ 2 - 4 * t + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
