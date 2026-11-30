-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:45:02.844403+00:00
-- url     : https://prove2.me/submissions/45b33337-8427-4332-b4c5-fa1525e6fad3

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Theorems.hex_f7.hex_42.Thm_DirichletTransform_analyticOnNhd_continuedRegCarlsonResolvent
public import Theorems.hex_9a.hex_b2.Thm_DirichletTransform_continuedRegCarlsonResolvent_eq_native

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ)
    {z : ι → ℂ} {s : ℂ} (hs : (s, z) ∈ carlsonResolventDomain) :
    IsRegCarlsonContinuation (fun w => (s - w) ^ (-(n + 1 : ℤ))) z
      (fun b => continuedRegCarlsonResolvent n b z s) := by
  refine ⟨?_, fun b hb => continuedRegCarlsonResolvent_eq_native n hb hs⟩
  intro b _
  exact (analyticOnNhd_continuedRegCarlsonResolvent n (b, s, z) ⟨mem_univ _, hs⟩).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl
end DirichletTransform
