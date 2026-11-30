-- Prove2me | solution 1 for BddSupp.continuous_gradPotReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:31.253526+00:00
-- url     : https://prove2.me/submissions/4c05af98-8003-4064-996d-86c750e41fb0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_d5.hex_17.Thm_continuous_gradReg
public import Theorems.hex_dc.hex_02.Thm_norm_gradReg_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gradPotReg ε f) := by
  have hcg := continuous_gradReg hε.ne'
  refine continuous_of_dominated (bound := fun η => |f η| * (1 / ε)) (fun x => ?_) (fun x => ?_)
    (hf.integrable.abs.mul_const _) ?_
  · exact hf.meas.smul (hcg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun η => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_gradReg_le hε _) (abs_nonneg _)
  · exact Eventually.of_forall fun η =>
      (by
        exact Continuous.smul (f := fun _ : ℂ => f η)
          (g := fun x : ℂ => gradReg ε (x - η)) continuous_const
          (hcg.comp (continuous_id.sub continuous_const)))
end BddSupp
