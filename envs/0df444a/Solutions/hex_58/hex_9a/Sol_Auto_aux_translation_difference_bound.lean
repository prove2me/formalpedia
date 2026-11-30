-- Prove2me | solution 1 for Auto.aux_translation_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:07.71278+00:00
-- url     : https://prove2.me/submissions/95c4711f-4d39-49df-83a7-5f19b6f07a29

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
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
    {f : RealPlane → ℝ} (hf : MemW0 f) (p : RealPlane) :
    (∫ v : RealPlane, ‖f (v - p) - f v‖) ≤
      2 * ∫ v : RealPlane, ‖f v‖ := by
  have hf_int : Integrable f :=
    Auto.aux_memW0_integrable_of_addHaar hf
  have hshift : Integrable (fun v : RealPlane => f (v - p)) :=
    hf_int.comp_sub_right p
  have hleft : Integrable (fun v : RealPlane => ‖f (v - p) - f v‖) :=
    (hshift.sub hf_int).norm
  have hright : Integrable (fun v : RealPlane => ‖f (v - p)‖ + ‖f v‖) :=
    hshift.norm.add hf_int.norm
  calc
    (∫ v : RealPlane, ‖f (v - p) - f v‖) ≤
        ∫ v : RealPlane, (‖f (v - p)‖ + ‖f v‖) := by
          apply integral_mono hleft hright
          intro v
          exact norm_sub_le _ _
    _ = (∫ v : RealPlane, ‖f (v - p)‖) + ∫ v : RealPlane, ‖f v‖ := by
          rw [integral_add hshift.norm hf_int.norm]
    _ = 2 * ∫ v : RealPlane, ‖f v‖ := by
          rw [integral_sub_right_eq_self (fun v : RealPlane => ‖f v‖) p]
          ring
end Auto
