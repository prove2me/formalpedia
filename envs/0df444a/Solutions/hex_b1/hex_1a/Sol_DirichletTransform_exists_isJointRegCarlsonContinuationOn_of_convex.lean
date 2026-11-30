-- Prove2me | solution 1 for DirichletTransform.exists_isJointRegCarlsonContinuationOn_of_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:30.091218+00:00
-- url     : https://prove2.me/submissions/a58ee815-e790-4e6c-8fa5-1585d6ae618d

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Theorems.hex_0b.hex_91.Thm_DirichletTransform_exists_joint_isRegCarlsonContinuation


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ, IsJointRegCarlsonContinuationOn D f G := by
  obtain ⟨G, hG, hGeq⟩ := exists_joint_isRegCarlsonContinuation hDo hDc hf (ι := ι)
  exact ⟨G, hG, fun z hz => (hGeq z ((subset_convexHull ℝ (Set.range z)).trans hz)).2⟩
end DirichletTransform
