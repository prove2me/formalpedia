-- Prove2me | solution 1 for BddSupp.integrable_gradKer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:20.193032+00:00
-- url     : https://prove2.me/submissions/ee159988-22b3-44a0-a07f-04ffee9fb2f3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_8b.hex_d3.Thm_integrableOn_ball_inv_norm
public import Theorems.hex_96.hex_9e.Thm_BddSupp_integrable_smul
public import Theorems.hex_64.hex_19.Thm_measurable_gradKer
public import Theorems.hex_eb.hex_21.Thm_norm_gradKer
public import Theorems.hex_03.hex_c8.Thm_closedBall_subset_ball_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) (w : ℂ) :
    Integrable (fun η => f η • gradKer (w - η)) := by
  set R := ‖w‖ + ρ + 1
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball w R := closedBall_subset_ball_sub le_rfl
  refine hf.integrable_smul measurableSet_ball ?_ hsub
  refine Integrable.mono' (integrableOn_ball_sub (integrableOn_ball_inv_norm R) w) ?_ ?_
  · exact (measurable_gradKer.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun η => (norm_gradKer _).le
end BddSupp
