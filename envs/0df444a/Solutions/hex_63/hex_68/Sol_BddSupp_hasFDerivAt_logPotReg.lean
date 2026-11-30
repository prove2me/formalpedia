-- Prove2me | solution 1 for BddSupp.hasFDerivAt_logPotReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:45.663951+00:00
-- url     : https://prove2.me/submissions/6cf1d1ec-2398-4372-90ef-dfd586b0c041

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_d5.hex_17.Thm_continuous_gradReg
public import Theorems.hex_45.hex_a9.Thm_hasFDerivAt_logReg
public import Theorems.hex_dc.hex_02.Thm_norm_gradReg_le
public import Theorems.hex_b5.hex_1e.Thm_continuous_logReg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    HasFDerivAt (logPotReg ε f) (gradPotReg ε f w) w := by
  have hc := continuous_logReg hε.ne'
  have hcg := continuous_gradReg hε.ne'
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun η => |f η| * (1 / ε))
    (F := fun x η => logReg ε (x - η) * f η) (F' := fun x η => f η • gradReg ε (x - η))
    (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.meas
  · exact hf.integrable_mul measurableSet_closedBall
      ((hc.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)) subset_rfl
  · exact hf.meas.smul (hcg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun η x _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_gradReg_le hε _) (abs_nonneg _)
  · exact hf.integrable.abs.mul_const _
  · refine Eventually.of_forall fun η x _ => ?_
    have h := ((hasFDerivAt_logReg hε.ne' (x - η)).comp x
      ((hasFDerivAt_id x).sub_const η)).mul_const (f η)
    convert! h using 1
end BddSupp
