-- Prove2me | solution 2 for ThreeSum.LightPolynomialCoefficient.raw_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:02.37179+00:00
-- url     : https://prove2.me/submissions/3258e6eb-031c-4540-a3ee-d8b7a00336f5

import Mathlib
import Definitions.hex_11.hex_6c.Def_Submission_ThreeSum_LightRadixDigit
import Definitions.hex_f3.hex_50.Def_Submission_ThreeSum_LightPolynomialCoefficient
set_option autoImplicit false
open ThreeSum ThreeSum.LightPolynomialCoefficient
open Light Finset
set_option maxHeartbeats 2000000
theorem solution (f g : ℕ → ℕ) (m k : ℕ) : rawCoefficient f g 0 m k=0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rawCoefficient; first | rfl | simp_all | ring | omega | grind | aesop)
