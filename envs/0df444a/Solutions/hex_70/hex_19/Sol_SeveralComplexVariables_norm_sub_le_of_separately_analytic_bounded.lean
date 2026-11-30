-- Prove2me | solution 1 for SeveralComplexVariables.norm_sub_le_of_separately_analytic_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:16.446506+00:00
-- url     : https://prove2.me/submissions/c7ad630b-8ed7-4db0-b797-2f1ece6da88b

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Theorems.hex_11.hex_45.Thm_SeveralComplexVariables_norm_sub_le_sum_of_update
public import Theorems.hex_f8.hex_b6.Thm_SeveralComplexVariables_update_mem_closedBall_of_mem
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_df.hex_78.Thm_SeveralComplexVariables_norm_partialDeriv_le_of_slice
public import Theorems.hex_ec.hex_b1.Thm_SeveralComplexVariables_update_mem_closedBall
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {f : (ι → ℂ) → F}
    {c : ι → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c (2 * r), ∀ i,
      AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hM : ∀ z ∈ closedBall c (2 * r), ‖f z‖ ≤ M)
    {x y : ι → ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖f y - f x‖ ≤ (Fintype.card ι : ℝ) * (M / r) * ‖y - x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c (mem_closedBall_self (by positivity)))
  have hsmall : closedBall c r ⊆ closedBall c (2 * r) := closedBall_subset_closedBall (by linarith)
  have hdiff (z : ι → ℂ) (i : ι) (w : ℂ) (hw : update z i w ∈ closedBall c (2 * r)) :
      DifferentiableAt ℂ (fun v => f (update z i v)) w := by
    simpa only [update_idem, update_self] using (hf _ hw i).differentiableAt
  have hcoord (z : ι → ℂ) (hz : z ∈ closedBall c r) (i : ι) (w : ℂ)
      (hw : w ∈ closedBall (c i) r) :
      ‖f (update z i w) - f z‖ ≤ (M / r) * ‖w - z i‖ := by
    have hder (v : ℂ) (hv : v ∈ closedBall (c i) r) :
        ‖deriv (fun a => f (update z i a)) v‖ ≤ M / r := by
      have hp := update_mem_closedBall_of_mem hr.le hz i hv
      have hball : closedBall (update z i v) r ⊆ closedBall c (2 * r) :=
        closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hp])
      have hslice := norm_partialDeriv_le_of_slice (f := f) (z := update z i v) i hr
        (fun a ha => (hdiff (update z i v) i a
          (hball (update_mem_closedBall hr.le ha))).differentiableWithinAt)
        (fun a ha => hM _ (hball (update_mem_closedBall hr.le (sphere_subset_closedBall ha))))
      simpa only [partialDeriv, update_idem, update_self] using hslice
    have hzi : z i ∈ closedBall (c i) r := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp hz) i
    simpa only [update_eq_self] using
      (convex_closedBall (c i) r).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => hdiff z i v (hsmall (update_mem_closedBall_of_mem hr.le hz i hv)))
        hder hzi hw
  have hprod : closedBall c r = Set.pi univ (fun i => closedBall (c i) r) := closedBall_pi c hr.le
  have hsum := norm_sub_le_sum_of_update (C := M / r)
    (fun z hz i w hw => hcoord z (hprod.symm ▸ hz) i w hw) (hprod ▸ hx) (hprod ▸ hy)
  refine hsum.trans ?_
  calc
    ∑ i, (M / r) * ‖y i - x i‖ ≤ ∑ i : ι, (M / r) * ‖y - x‖ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i)
        (div_nonneg hM0 hr.le))
    _ = _ := by simp [mul_assoc]
end SeveralComplexVariables
