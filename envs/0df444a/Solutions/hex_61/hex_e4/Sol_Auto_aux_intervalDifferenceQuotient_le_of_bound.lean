-- Prove2me | solution 1 for Auto.aux_intervalDifferenceQuotient_le_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:58.57164+00:00
-- url     : https://prove2.me/submissions/23bd567a-8fc6-4b19-b432-0b97c87fc019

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
theorem _root_.solution (f : ℝ → ℝ) (A r x : ℝ)
    (hr : 0 < r) (hbound : ∀ z : ℝ, |f z| ≤ A) :
    |(f (x + r) - f (x - r)) / (2 * r)| ≤ A / r := by
  have hden : 0 < 2 * r := by positivity
  rw [abs_div, abs_of_pos hden]
  calc
    |f (x + r) - f (x - r)| / (2 * r) ≤
        (|f (x + r)| + |f (x - r)|) / (2 * r) := by
      apply div_le_div_of_nonneg_right _ hden.le
      simpa using (abs_sub_le (f (x + r)) 0 (f (x - r)))
    _ ≤ (A + A) / (2 * r) :=
      div_le_div_of_nonneg_right (add_le_add (hbound _) (hbound _)) hden.le
    _ = A / r := by field_simp; ring
end Auto
