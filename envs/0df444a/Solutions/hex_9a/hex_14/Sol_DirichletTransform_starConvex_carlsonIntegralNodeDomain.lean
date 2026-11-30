-- Prove2me | solution 1 for DirichletTransform.starConvex_carlsonIntegralNodeDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:59.627797+00:00
-- url     : https://prove2.me/submissions/3738d6c7-b703-4af3-b95e-0a9233b95d15

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Theorems.hex_b4.hex_c5.Thm_DirichletTransform_mem_carlsonIntegralNodeDomain_iff
public import Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply
public import Theorems.hex_23.hex_9b.Thm_DirichletTransform_carlsonAffineForm_const


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {D : Set ℂ} {c : ℂ}
    (hD : StarConvex ℝ c D) :
    StarConvex ℝ (fun _ : ι => c) (carlsonIntegralNodeDomain D) := by
  intro z hz a b ha hb hab
  apply mem_carlsonIntegralNodeDomain_iff.mpr
  intro u hu
  have heq : carlsonAffineForm (a • (fun _ : ι => c) + b • z) u =
      a • c + b • carlsonAffineForm z u := by
    rw [← carlsonAffineFormCLM_apply, map_add,
      LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
      carlsonAffineFormCLM_apply, carlsonAffineFormCLM_apply,
      carlsonAffineForm_const hu]
  rw [heq]
  exact hD (mem_carlsonIntegralNodeDomain_iff.mp hz u hu) ha hb hab
end DirichletTransform
