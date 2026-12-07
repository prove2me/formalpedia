-- Prove2me | solution 2 for ArithmeticTriangleRemovalInVectorSpaces.mul_min_div_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:03:26.260262+00:00
-- url     : https://prove2.me/submissions/124321ac-88a3-4892-b4e1-bf442481a741

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Definitions.hex_b8.hex_53.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_Tightness_Exponent
set_option autoImplicit true
@[expose] public section
public section
open ArithmeticTriangleRemovalInVectorSpaces
theorem solution {c η : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hη : 0 < η) :
    0 < c * min (1 - c) (c * η / 2) / 2 := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
