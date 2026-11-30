-- Prove2me | solution 1 for DirichletTransform.IsJointRegCarlsonContinuationOn.congr_fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:56.643335+00:00
-- url     : https://prove2.me/submissions/0e05aa76-825f-47c9-9b2a-4d9b383c07e4

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr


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
    {D : Set ℂ} {f g : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) (hfg : Set.EqOn f g D) :
    IsJointRegCarlsonContinuationOn D g G := by
  refine ⟨hG.1, ?_⟩
  intro z hz b hb
  apply (hG.2 z hz hb).trans
  apply regDirichletIntegral_congr
  intro u hu
  exact hfg (hz (carlsonAffineForm_mem_convexHull z hu))
end IsJointRegCarlsonContinuationOn
end DirichletTransform
