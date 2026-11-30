-- Prove2me | solution 1 for Auto.aux_raw_approximate_identity_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:18.971958+00:00
-- url     : https://prove2.me/submissions/3d24da54-0340-41e0-8f96-6a57f063aca8

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_12.hex_df.Thm_Auto_aux_raw_approximate_identity_L1
public import Theorems.hex_fb.hex_1a.Thm_Auto_aux_l1_to_l2_tendsto_of_uniform_bound
public import Theorems.hex_9e.hex_8b.Thm_Auto_aux_raw_approximate_identity_error_bound
public import Theorems.hex_75.hex_4b.Thm_Auto_aux_raw_approximate_identity_error_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f psi : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (htrans : Tendsto (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖)
      (nhds 0) (nhds 0)) :
    Tendsto (fun t : ℝ => eLpNorm (fun x : ℝ =>
      aux_realConvolution f (aux_realRescaled t psi) x - f x) 2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let e : ℝ → ℝ → ℝ := fun t x =>
    aux_realConvolution f (aux_realRescaled t psi) x - f x
  let D : ℝ := 2 * C * ∫ y : ℝ, ‖psi y‖
  have hInt : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), Integrable (e t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact aux_raw_approximate_identity_error_integrable f psi hf hfm hpsi hpsim C hC hmass t ht
  have hMeas : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), AEStronglyMeasurable (e t) := by
    filter_upwards [hInt] with t ht
    exact ht.aestronglyMeasurable
  have hBound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ᵐ x : ℝ, ‖e t x‖ ≤ D := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [] with x
    exact aux_raw_approximate_identity_error_bound f psi hf hfm hpsi hpsim C hC hmass t ht x
  have hL1 : Tendsto (fun t : ℝ => ∫ x : ℝ, ‖e t x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [e, Real.norm_eq_abs] using
      aux_raw_approximate_identity_L1 f psi hf hfm hpsi hpsim C hC hmass htrans
  simpa [e] using aux_l1_to_l2_tendsto_of_uniform_bound e D hInt hMeas hBound hL1
end Auto
