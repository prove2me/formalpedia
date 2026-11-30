-- Prove2me | solution 1 for Auto.aux_w0_translation_tendsto_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:08.497182+00:00
-- url     : https://prove2.me/submissions/c6a63a6e-0f87-4349-a754-f86ec50444ad

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_49.hex_14.Thm_Auto_MemW0_aux_integrable_envelope
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall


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
    Tendsto (fun p : RealPlane => ∫ v : RealPlane, ‖f (v - p) - f v‖)
      (nhds 0) (nhds 0) := by
  let B : RealPlane → ℝ := fun v => 2 * wienerEnvelope f 1 v
  have hB_int : Integrable B := by
    exact hf.aux_integrable_envelope.const_mul 2
  have hsmall : ∀ᶠ p : RealPlane in nhds 0, ‖p‖ ≤ 1 := by
    exact Metric.eventually_nhds_iff.2 ⟨1, zero_lt_one, by
      intro p hp
      simpa [dist_zero_right] using hp.le⟩
  have hmeas : ∀ᶠ p : RealPlane in nhds 0,
      AEStronglyMeasurable (fun v : RealPlane => ‖f (v - p) - f v‖) := by
    filter_upwards [] with p
    exact ((hf.aux_continuous.comp (continuous_id.sub continuous_const)).sub
      hf.aux_continuous).norm.aestronglyMeasurable
  have hbound : ∀ᶠ p : RealPlane in nhds 0,
      ∀ᵐ v : RealPlane, ‖‖f (v - p) - f v‖‖ ≤ B v := by
    filter_upwards [hsmall] with p hp
    filter_upwards [] with v
    have hpball : v - p ∈ closedBall v 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa using hp
    have hzero : v ∈ closedBall v 1 := Metric.mem_closedBall_self zero_le_one
    have hfirst : ‖f (v - p)‖ ≤ wienerEnvelope f 1 v :=
      aux_norm_le_wienerEnvelope_of_mem_closedBall hf.aux_continuous hpball
    have hsecond : ‖f v‖ ≤ wienerEnvelope f 1 v :=
      aux_norm_le_wienerEnvelope_of_mem_closedBall hf.aux_continuous hzero
    dsimp [B]
    simp only [abs_of_nonneg (abs_nonneg _)]
    calc
      ‖f (v - p) - f v‖ ≤ ‖f (v - p)‖ + ‖f v‖ := norm_sub_le _ _
      _ ≤ wienerEnvelope f 1 v + wienerEnvelope f 1 v := add_le_add hfirst hsecond
      _ = 2 * wienerEnvelope f 1 v := by ring
  have hlim : ∀ᵐ v : RealPlane,
      Tendsto (fun p : RealPlane => ‖f (v - p) - f v‖) (nhds 0) (nhds (0 : ℝ)) := by
    filter_upwards [] with v
    have harg : Tendsto (fun p : RealPlane => v - p) (nhds 0) (nhds v) := by
      have hconst : Tendsto (fun _ : RealPlane => v) (nhds 0) (nhds v) :=
        tendsto_const_nhds
      have hid : Tendsto (fun p : RealPlane => p) (nhds 0) (nhds 0) := tendsto_id
      simpa using hconst.sub hid
    have hdiff : Tendsto (fun p : RealPlane => f (v - p) - f v) (nhds 0) (nhds 0) := by
      have hconst : Tendsto (fun _ : RealPlane => f v) (nhds 0) (nhds (f v)) :=
        tendsto_const_nhds
      simpa only [Function.comp_apply, sub_self] using
        ((hf.aux_continuous.tendsto v).comp harg).sub hconst
    simpa using hdiff.norm
  simpa using
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB_int hlim)
end Auto
