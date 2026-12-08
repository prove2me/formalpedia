-- Prove2me | solution 3 for ArithmeticTriangleRemovalInVectorSpaces.mul_min_div_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:17.545486+00:00
-- url     : https://prove2.me/submissions/70987b90-7e3e-4780-9840-67c93457fe96

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Definitions.hex_b8.hex_53.Def_LeanPool_ArithmeticTriangleRemovalInVectorSpaces_Tightness_Exponent
set_option autoImplicit true
@[expose] public section
public section
open ArithmeticTriangleRemovalInVectorSpaces
theorem solution {c η : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hη : 0 < η) :
    0 < c * min (1 - c) (c * η / 2) / 2 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold min; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
