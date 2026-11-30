-- Prove2me | solution 1 for SeveralComplexVariables.exists_lipschitzOnWith_of_separately_analytic_locally_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:02.653487+00:00
-- url     : https://prove2.me/submissions/e51fc892-96ec-4ecd-90c1-7e5c909af6f0

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Theorems.hex_70.hex_19.Thm_SeveralComplexVariables_norm_sub_le_of_separately_analytic_bounded
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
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
theorem _root_.solution
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    {c : ι → ℂ} (hc : c ∈ U) (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) :
    ∃ r > 0, ∃ C : ℝ≥0, LipschitzOnWith C f (closedBall c r) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds hc) hM)
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans
    (hball (mem_closedBall_self hR.le)).2
  have hr : 0 < R / 2 := by positivity
  have htwo : 2 * (R / 2) = R := by ring
  have hfa : ∀ z ∈ closedBall c (2 * (R / 2)), ∀ i,
      AnalyticAt ℂ (fun w => f (update z i w)) (z i) := by
    intro z hz
    exact hf z (hball (by simpa only [htwo] using hz)).1
  have hbound : ∀ z ∈ closedBall c (2 * (R / 2)), ‖f z‖ ≤ M := by
    intro z hz
    exact (hball (by simpa only [htwo] using hz)).2
  refine ⟨R / 2, hr, ⟨(Fintype.card ι : ℝ) * (M / (R / 2)), by positivity⟩, ?_⟩
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  exact norm_sub_le_of_separately_analytic_bounded hr hfa hbound hy hx
end SeveralComplexVariables
