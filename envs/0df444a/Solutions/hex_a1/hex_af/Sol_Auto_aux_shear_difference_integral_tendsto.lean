-- Prove2me | solution 1 for Auto.aux_shear_difference_integral_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:54.671233+00:00
-- url     : https://prove2.me/submissions/9aad0c2e-eaa5-4e0e-b612-1e73c71fe3b0

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ae.hex_25.Thm_Auto_aux_integrable_shear_difference
public import Theorems.hex_ed.hex_61.Thm_Auto_aux_shear_difference_pointwise_tendsto
public import Theorems.hex_6a.hex_a4.Thm_Auto_aux_shear_difference_pointwise_bound
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) :
    Tendsto (fun t : ℝ => ∫ q : ℝ, ∫ v : RealPlane,
      ‖standardBump q * (f (v - q • (t, t)) - f v)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let B : ℝ → ℝ := fun q =>
    (2 * ∫ v : RealPlane, ‖f v‖) * |standardBump q|
  have hB_int : Integrable B := by
    exact (aux_integrable_standardBump.norm).const_mul _
  have hmeas : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (fun q : ℝ => ∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖) := by
    filter_upwards [] with t
    exact (aux_integrable_shear_difference hf t).integral_norm_prod_right.aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ᵐ q : ℝ,
      ‖∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖‖ ≤ B q := by
    filter_upwards [] with t
    filter_upwards [] with q
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact aux_shear_difference_pointwise_bound hf t q
  have hlim : ∀ᵐ q : ℝ,
      Tendsto (fun t : ℝ => ∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    filter_upwards [] with q
    exact aux_shear_difference_pointwise_tendsto hf q
  simpa using
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB_int hlim)
end Auto
