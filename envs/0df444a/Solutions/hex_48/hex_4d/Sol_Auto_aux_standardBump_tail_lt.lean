-- Prove2me | solution 1 for Auto.aux_standardBump_tail_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:07.038431+00:00
-- url     : https://prove2.me/submissions/ea94c87b-3922-4e6e-852d-8c6119d700eb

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
theorem _root_.solution (ε x : ℝ) (hε : 0 < ε)
    (hx : max 1 (24 / ε) < |x|) :
    24 * (1 + x ^ 2)⁻¹ < ε := by
  have habsone : 1 ≤ |x| := by
    calc
      1 ≤ max 1 (24 / ε) := le_max_left _ _
      _ ≤ |x| := hx.le
  have habsden : |x| ≤ 1 + x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hdiv : 24 / ε < 1 + x ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hx) habsden
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hcross : 24 < (1 + x ^ 2) * ε :=
    (div_lt_iff₀ hε).mp hdiv
  rw [show 24 * (1 + x ^ 2)⁻¹ = 24 / (1 + x ^ 2) by field_simp]
  exact (div_lt_iff₀ hden).2 (by nlinarith)
end Auto
