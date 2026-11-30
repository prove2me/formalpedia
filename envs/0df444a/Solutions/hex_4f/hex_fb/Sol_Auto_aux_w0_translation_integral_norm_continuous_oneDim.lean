-- Prove2me | solution 1 for Auto.aux_w0_translation_integral_norm_continuous_oneDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:12.266595+00:00
-- url     : https://prove2.me/submissions/ec53dcec-ffcd-4e50-9f64-462e54caaeec

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_8a.hex_86.Thm_Auto_aux_w0_translation_tendsto_integral_norm_oneDim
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
    {f : ℝ → ℝ} (hf : MemW0 f) :
    Continuous (fun p : ℝ => ∫ z : ℝ, ‖f (z - p) - f z‖) := by
  let ω : ℝ → ℝ := fun p => ∫ z : ℝ, ‖f (z - p) - f z‖
  have hfint : Integrable f :=
    Auto.aux_memW0_integrable_of_addHaar hf
  have hω_diff (p p₀ : ℝ) : |ω p - ω p₀| ≤ ω (p - p₀) := by
    have hA : Integrable (fun z : ℝ => f (z - p) - f z) :=
      (hfint.comp_sub_right p).sub hfint
    have hB : Integrable (fun z : ℝ => f (z - p₀) - f z) :=
      (hfint.comp_sub_right p₀).sub hfint
    have hR : Integrable (fun z : ℝ => ‖f (z - p) - f (z - p₀)‖) :=
      ((hfint.comp_sub_right p).sub (hfint.comp_sub_right p₀)).norm
    have hL : Integrable (fun z : ℝ =>
        |‖f (z - p) - f z‖ - ‖f (z - p₀) - f z‖|) :=
      (hA.norm.sub hB.norm).norm
    have hbound (z : ℝ) :
        |‖f (z - p) - f z‖ - ‖f (z - p₀) - f z‖| ≤
          ‖f (z - p) - f (z - p₀)‖ := by
      calc
        |‖f (z - p) - f z‖ - ‖f (z - p₀) - f z‖| ≤
            ‖(f (z - p) - f z) - (f (z - p₀) - f z)‖ :=
              abs_norm_sub_norm_le _ _
        _ = ‖f (z - p) - f (z - p₀)‖ := by ring_nf
    have htranslate :
        (∫ z : ℝ, ‖f (z - p) - f (z - p₀)‖) = ω (p - p₀) := by
      change (∫ z : ℝ, ‖f (z - p) - f (z - p₀)‖) =
        ∫ z : ℝ, ‖f (z - (p - p₀)) - f z‖
      calc
        (∫ z : ℝ, ‖f (z - p) - f (z - p₀)‖) =
            ∫ z : ℝ, ‖f ((z - p₀) - (p - p₀)) - f (z - p₀)‖ := by
              apply integral_congr_ae
              filter_upwards [] with z
              congr 2; ring_nf
        _ = ∫ z : ℝ, ‖f (z - (p - p₀)) - f z‖ :=
              integral_sub_right_eq_self (fun z : ℝ => ‖f (z - (p - p₀)) - f z‖) p₀
    change |(∫ z : ℝ, ‖f (z - p) - f z‖) -
        ∫ z : ℝ, ‖f (z - p₀) - f z‖| ≤ _
    rw [← integral_sub hA.norm hB.norm]
    calc
      |∫ z : ℝ, (‖f (z - p) - f z‖ - ‖f (z - p₀) - f z‖)| ≤
          ∫ z : ℝ, |‖f (z - p) - f z‖ - ‖f (z - p₀) - f z‖| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, ‖f (z - p) - f (z - p₀)‖ :=
            integral_mono hL hR hbound
      _ = ω (p - p₀) := htranslate
  rw [continuous_iff_continuousAt]
  intro p₀
  change Tendsto ω (nhds p₀) (nhds (ω p₀))
  have harg : Tendsto (fun p : ℝ => p - p₀) (nhds p₀) (nhds 0) := by
    have hconst : Tendsto (fun _ : ℝ => p₀) (nhds p₀) (nhds p₀) := tendsto_const_nhds
    have hid : Tendsto (fun p : ℝ => p) (nhds p₀) (nhds p₀) := tendsto_id
    simpa using hid.sub hconst
  have hω_zero : Tendsto ω (nhds 0) (nhds 0) := by
    simpa only [ω] using aux_w0_translation_tendsto_integral_norm_oneDim hf
  have hupper : Tendsto (fun p : ℝ => ω (p - p₀)) (nhds p₀) (nhds 0) :=
    hω_zero.comp harg
  have habs : Tendsto (fun p : ℝ => |ω p - ω p₀|) (nhds p₀) (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhds p₀) (nhds 0)) hupper
    · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
    · exact Filter.Eventually.of_forall fun p => hω_diff p p₀
  have hsub : Tendsto (fun p : ℝ => ω p - ω p₀) (nhds p₀) (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).2 (by
      simpa only [Real.norm_eq_abs] using habs)
  simpa using hsub.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ω p₀) (nhds p₀) (nhds (ω p₀)))
end Auto
