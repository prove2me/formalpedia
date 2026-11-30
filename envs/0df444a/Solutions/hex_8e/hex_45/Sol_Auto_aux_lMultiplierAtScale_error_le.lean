-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:36.112521+00:00
-- url     : https://prove2.me/submissions/a1116d70-fc10-4fbe-b01d-e57fadcfd54b

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_ae.hex_25.Thm_Auto_aux_integrable_shear_difference
public import Theorems.hex_95.hex_0b.Thm_Auto_aux_lMultiplierAtScale_scaled_convolution_difference
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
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
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) (ht : 0 < t) :
    (∫ v : RealPlane, |(∫ p : ℝ,
      f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|) ≤
      ∫ q : ℝ, ∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖ := by
  let : MeasureSpace (RealPlane × ℝ) := Measure.prod.measureSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hphi : MemW0 (standardBumpRescale t) := aux_standardBumpRescale_memW0 ht
  have hconv := Auto.aux_memW0_convolutionAlong
    f hf (standardBumpRescale t) hphi (1, 1)
  have hconv_int : Integrable (fun v : RealPlane => ∫ p : ℝ,
      f (v.1 - p, v.2 - p) * standardBumpRescale t p) := by
    have hconv' : Integrable (fun v : RealPlane => ∫ p : ℝ,
        f (v - p • (1, 1)) * standardBumpRescale t p) :=
      Auto.aux_memW0_integrable_of_addHaar hconv
    convert hconv' using 1
    funext v
    rcases v with ⟨v₁, v₂⟩
    simp [smul_eq_mul, sub_eq_add_neg]
  have hf_int : Integrable f :=
    Auto.aux_memW0_integrable_of_addHaar hf
  have hleft : Integrable (fun v : RealPlane =>
      |(∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hconv_int.sub hf_int).norm
  have hD : Integrable (fun z : RealPlane × ℝ =>
      standardBump z.2 * (f (z.1 - z.2 • (t, t)) - f z.1)) :=
    aux_integrable_shear_difference hf t
  have hright : Integrable (fun v : RealPlane => ∫ q : ℝ,
      ‖standardBump q * (f (v - q • (t, t)) - f v)‖) := by
    simpa only [Measure.volume_eq_prod] using hD.integral_norm_prod_left
  calc
    (∫ v : RealPlane, |(∫ p : ℝ,
      f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|) ≤
        ∫ v : RealPlane, ∫ q : ℝ,
          ‖standardBump q * (f (v - q • (t, t)) - f v)‖ := by
      apply integral_mono hleft hright
      intro v
      change |(∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v| ≤
        ∫ q : ℝ, ‖standardBump q * (f (v - q • (t, t)) - f v)‖
      rw [← Real.norm_eq_abs, aux_lMultiplierAtScale_scaled_convolution_difference hf t ht v]
      exact norm_integral_le_integral_norm _
    _ = ∫ q : ℝ, ∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖ := by
      let D : RealPlane → ℝ → ℝ := fun v q =>
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖
      simpa only [D, Function.uncurry, Measure.volume_eq_prod] using
        (integral_integral_swap hD.norm)
end Auto
