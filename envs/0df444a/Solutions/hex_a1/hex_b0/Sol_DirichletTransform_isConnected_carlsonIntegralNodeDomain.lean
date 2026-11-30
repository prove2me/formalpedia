-- Prove2me | solution 1 for DirichletTransform.isConnected_carlsonIntegralNodeDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:44.223196+00:00
-- url     : https://prove2.me/submissions/0e4ac744-09f2-46f3-8ae7-2b6969b30b51

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Theorems.hex_d5.hex_ed.Thm_DirichletTransform_const_mem_carlsonIntegralNodeDomain
public import Theorems.hex_9a.hex_14.Thm_DirichletTransform_starConvex_carlsonIntegralNodeDomain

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
    (hD : StarConvex ℝ c D) (hc : c ∈ D) :
    IsConnected (carlsonIntegralNodeDomain (ι := ι) D) :=
  ((starConvex_carlsonIntegralNodeDomain hD).isPathConnected
    (const_mem_carlsonIntegralNodeDomain hc)).isConnected
end DirichletTransform
