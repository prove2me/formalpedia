-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:58:09.890254+00:00
-- url     : https://prove2.me/submissions/8e54ea08-65cc-4537-a7ba-104e89c1e19f

import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic

set_option autoImplicit true
section
section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
theorem _root_.solution {t x : ℝ}
    (ht : 0 < t) : scaledBracketBump 2 t x ≤ t⁻¹  := by
  unfold scaledBracketBump
  rw [inv_pow]
  have h1 : (1:ℝ) ≤ (1 + |t⁻¹ * x|)^2 := one_le_pow₀ (by linarith [abs_nonneg (t⁻¹ * x)])
  have h2 := inv_le_one_of_one_le₀ h1
  calc t⁻¹ * ((1 + |t⁻¹ * x|) ^ 2)⁻¹ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = t⁻¹ := mul_one _


