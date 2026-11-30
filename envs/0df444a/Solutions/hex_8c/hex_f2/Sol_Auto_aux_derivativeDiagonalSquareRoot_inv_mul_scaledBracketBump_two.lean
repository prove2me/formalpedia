-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:30.371271+00:00
-- url     : https://prove2.me/submissions/8f4367f2-c23d-46a0-bb6b-f52c3c53678e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ}
    (ht : 0 < t) :
    t⁻¹ * scaledBracketBump 2 t x = (t + |x|)⁻¹ ^ 2 := by
  unfold scaledBracketBump
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  have hpos : 0 < t + |x| := by positivity
  field_simp [ne_of_gt ht, ne_of_gt hpos]
end Auto
