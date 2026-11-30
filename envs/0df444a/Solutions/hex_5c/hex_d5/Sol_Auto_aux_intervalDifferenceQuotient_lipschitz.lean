-- Prove2me | solution 1 for Auto.aux_intervalDifferenceQuotient_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:35.527967+00:00
-- url     : https://prove2.me/submissions/24e770a9-1865-48a4-95d6-c31a380b50e4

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
theorem _root_.solution (f : ℝ → ℝ) (L r x y : ℝ)
    (hr : 0 < r) (hLip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    |((f (x + r) - f (x - r)) / (2 * r)) -
      ((f (y + r) - f (y - r)) / (2 * r))| ≤ (L / r) * |x - y| := by
  have htri (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    calc
      |a - b| ≤ |a - 0| + |0 - b| := abs_sub_le a 0 b
      _ = |a| + |b| := by simp
  have hden : 0 < 2 * r := by positivity
  have hp : |f (x + r) - f (y + r)| ≤ L * |x - y| := by
    convert hLip (x + r) (y + r) using 1; ring_nf
  have hm : |f (x - r) - f (y - r)| ≤ L * |x - y| := by
    convert hLip (x - r) (y - r) using 1; ring_nf
  rw [show ((f (x + r) - f (x - r)) / (2 * r)) -
      ((f (y + r) - f (y - r)) / (2 * r)) =
      ((f (x + r) - f (y + r)) - (f (x - r) - f (y - r))) / (2 * r) by ring]
  rw [abs_div, abs_of_pos hden]
  calc
    |(f (x + r) - f (y + r)) - (f (x - r) - f (y - r))| / (2 * r) ≤
        (|f (x + r) - f (y + r)| + |f (x - r) - f (y - r)|) / (2 * r) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact htri _ _
    _ ≤ (L * |x - y| + L * |x - y|) / (2 * r) :=
      div_le_div_of_nonneg_right (add_le_add hp hm) hden.le
    _ = (L / r) * |x - y| := by field_simp; ring
end Auto
