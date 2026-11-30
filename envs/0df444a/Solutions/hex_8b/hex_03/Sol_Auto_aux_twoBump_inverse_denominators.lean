-- Prove2me | solution 1 for Auto.aux_twoBump_inverse_denominators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:35.883706+00:00
-- url     : https://prove2.me/submissions/c3e83015-5105-493c-b280-f96beb66dddd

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
theorem _root_.solution {A B D r n K : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hr : 0 < r)
    (hpow : D ^ n ≤ K * (A ^ n + r * B ^ n)) :
    r⁻¹ * A ^ (-n) * B ^ (-n) ≤
      K * D ^ (-n) * (A ^ (-n) + r⁻¹ * B ^ (-n)) := by
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, Real.rpow_neg hD.le]
  have hAp : 0 < A ^ n := Real.rpow_pos_of_pos hA _
  have hBp : 0 < B ^ n := Real.rpow_pos_of_pos hB _
  have hDp : 0 < D ^ n := Real.rpow_pos_of_pos hD _
  have hden : 0 < r * A ^ n * B ^ n * D ^ n := by positivity
  calc
    r⁻¹ * (A ^ n)⁻¹ * (B ^ n)⁻¹ = D ^ n / (r * A ^ n * B ^ n * D ^ n) := by
      field_simp
    _ ≤ (K * (A ^ n + r * B ^ n)) / (r * A ^ n * B ^ n * D ^ n) :=
      (div_le_div_iff_of_pos_right hden).mpr hpow
    _ = K * (D ^ n)⁻¹ * ((A ^ n)⁻¹ + r⁻¹ * (B ^ n)⁻¹) := by
      field_simp; ring
end Auto
