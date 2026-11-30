-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_scaled_convolution_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:38.73672+00:00
-- url     : https://prove2.me/submissions/7241b595-3013-49c4-b0e3-2c62a8beeed3

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_5f.hex_89.Thm_Auto_aux_lMultiplierAtScale_rescale_convolution
public import Theorems.hex_d2.hex_cf.Thm_Auto_aux_standardBump_integral_one
public import Theorems.hex_97.hex_11.Thm_Auto_aux_standardBump_memW0
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) (ht : 0 < t) (v : RealPlane) :
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v =
      ∫ q : ℝ, standardBump q * (f (v - q • (t, t)) - f v) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let P : RealPlane × ℝ → ℝ := fun z => f z.1 * standardBump z.2
  have hP : MemW0 P := by
    simpa [P] using hf.aux_mul_prod aux_standardBump_memW0
  have hPs : MemW0 (P ∘ Auto.aux_convolutionAlongShear (t, t)) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hP _
  have hA : Integrable (fun q : ℝ => f (v - q • (t, t)) * standardBump q) := by
    have hslice := hPs.aux_memW0_slice_of_addHaar v
    have hslice_int := Auto.aux_memW0_integrable_of_addHaar hslice
    convert hslice_int using 1
    funext q
    dsimp [P, Function.comp_def, Auto.aux_convolutionAlongShear]
  have hA' : Integrable (fun q : ℝ =>
      f (v.1 - t * q, v.2 - t * q) * standardBump q) := by
    convert hA using 1
    funext q
    rcases v with ⟨v₁, v₂⟩
    change f (v₁ - t * q, v₂ - t * q) * standardBump q =
      f (v₁ - q * t, v₂ - q * t) * standardBump q
    rw [mul_comm q t]
  have hB : Integrable (fun q : ℝ => f v * standardBump q) :=
    aux_integrable_standardBump.const_mul (f v)
  calc
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v =
        (∫ q : ℝ, f (v.1 - t * q, v.2 - t * q) * standardBump q) - f v := by
          rw [aux_lMultiplierAtScale_rescale_convolution f v t ht]
    _ = (∫ q : ℝ, f (v.1 - t * q, v.2 - t * q) * standardBump q) -
          f v * ∫ q : ℝ, standardBump q := by
          rw [aux_standardBump_integral_one, mul_one]
    _ = ∫ q : ℝ,
        f (v.1 - t * q, v.2 - t * q) * standardBump q - f v * standardBump q := by
          rw [← integral_const_mul]
          exact (integral_sub hA' hB).symm
    _ = ∫ q : ℝ, standardBump q * (f (v - q • (t, t)) - f v) := by
          apply integral_congr_ae
          filter_upwards [] with q
          have hv : v - q • (t, t) = (v.1 - t * q, v.2 - t * q) := by
            rcases v with ⟨v₁, v₂⟩
            change (v₁ - q * t, v₂ - q * t) = (v₁ - t * q, v₂ - t * q)
            rw [mul_comm q t]
          rw [hv]
          ring
end Auto
