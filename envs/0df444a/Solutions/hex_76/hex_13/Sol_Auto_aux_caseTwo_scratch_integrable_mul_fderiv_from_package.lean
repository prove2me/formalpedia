-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_integrable_mul_fderiv_from_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:44.72415+00:00
-- url     : https://prove2.me/submissions/836a07e4-3b65-4ae7-8591-f6ba0024009e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c9.hex_c0.Thm_Auto_aux_caseTwo_scratch_integrable_multiset_sum
public import Theorems.hex_e2.hex_25.Thm_Auto_aux_caseTwo_scratch_mul_multiset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {R g : ℝ → ℝ} {α : Type*} (Rcont : Continuous R)
    (P : Multiset α) (C : ℝ) (B : α → ℝ → ℝ)
    (hbound : ∀ p : ℝ,
      |fderiv ℝ g p 1| ≤ C * (P.map fun q => B q p).sum)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ => |R p| * B q p)) :
    Integrable (fun p : ℝ => R p * fderiv ℝ g p 1) := by
  let S : ℝ → ℝ := fun p => (P.map fun q => |R p| * B q p).sum
  have hS : Integrable S := by
    dsimp [S]
    exact scratch_integrable_multiset_sum P (fun q p => |R p| * B q p) hint
  have hpoint (p : ℝ) : ‖R p * fderiv ℝ g p 1‖ ≤ C * S p := by
    rw [norm_mul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left (hbound p) (abs_nonneg (R p))
    change |R p| * |fderiv ℝ g p 1| ≤
      |R p| * (C * (P.map fun q => B q p).sum) at h
    calc
      |R p| * |fderiv ℝ g p 1| ≤
          |R p| * (C * (P.map fun q => B q p).sum) := h
      _ = C * (|R p| * (P.map fun q => B q p).sum) := by ring
      _ = C * S p := by
        dsimp [S]
        rw [scratch_mul_multiset_sum]
  refine (hS.const_mul C).mono'
    (Rcont.aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ g 1).aestronglyMeasurable) ?_
  filter_upwards [] with p
  exact hpoint p
end Auto.aux_caseTwo
