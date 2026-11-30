-- Prove2me | solution 1 for DirichletTransform.IsJointRegCarlsonContinuationOn.isRegCarlsonContinuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:00:44.879045+00:00
-- url     : https://prove2.me/submissions/d6d8eb67-706a-4b96-99a3-98e05da8a1ce

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsJointRegCarlsonContinuationOn
theorem _root_.solution
    {D : Set ℂ} {f : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) {z : ι → ℂ}
    (hz : convexHull ℝ (Set.range z) ⊆ D) :
    IsRegCarlsonContinuation f z (fun b => G (b, z)) := by
  refine ⟨?_, hG.2 z hz⟩
  intro b _
  exact (hG.1 (b, z) ((subset_convexHull ℝ (Set.range z)).trans hz)).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl
end IsJointRegCarlsonContinuationOn
end DirichletTransform
