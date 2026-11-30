-- Prove2me | solution 1 for Auto.aux_standardBump_translation_integral_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:11.607188+00:00
-- url     : https://prove2.me/submissions/8cc43267-9d72-4c2f-8dcb-09ed3b5b44b2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (r : ℝ) :
    (∫ z : ℝ, ‖standardBump (z - r) - standardBump z‖) ≤
      2 * ∫ z : ℝ, ‖standardBump z‖ := by
  have hphi : Integrable (fun z : ℝ => ‖standardBump z‖) :=
    aux_integrable_standardBump.norm
  have hphi_trans : Integrable (fun z : ℝ => ‖standardBump (z - r)‖) := by
    simpa using hphi.comp_sub_right r
  have hdiff : Integrable (fun z : ℝ => standardBump (z - r) - standardBump z) :=
    (aux_integrable_standardBump.comp_sub_right r).sub aux_integrable_standardBump
  calc
    (∫ z : ℝ, ‖standardBump (z - r) - standardBump z‖) ≤
        ∫ z : ℝ, (‖standardBump (z - r)‖ + ‖standardBump z‖) := by
          exact integral_mono hdiff.norm (hphi_trans.add hphi)
            (fun z => norm_sub_le _ _)
    _ = (∫ z : ℝ, ‖standardBump (z - r)‖) + ∫ z : ℝ, ‖standardBump z‖ := by
          rw [integral_add hphi_trans hphi]
    _ = 2 * ∫ z : ℝ, ‖standardBump z‖ := by
          rw [integral_sub_right_eq_self (fun z : ℝ => ‖standardBump z‖) r]
          ring
end Auto
