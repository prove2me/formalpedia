-- Prove2me | solution 3 for NewtonianLipschitz.stationaryCubic_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:04.484176+00:00
-- url     : https://prove2.me/submissions/a602d24d-b9a3-418a-a1d7-7fe2d76f383c

module
public import Mathlib
public import Definitions.hex_1a.hex_f9.Def_NewtonianLipschitz_CubicCandidate
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (t : ℝ) :
    stationaryCubic t = 2 * t ^ 3 - 8 * t ^ 2 - 4 * t + 1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stationaryCubic; first | rfl | ring | abel | norm_num | simp_all | grind)
