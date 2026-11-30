-- Prove2me | solution 1 for DirichletTransform.mem_carlsonResolventDomain_of_not_mem_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:47:20.718128+00:00
-- url     : https://prove2.me/submissions/85325fd9-1c8e-473b-8612-1ba9da7a1409

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Theorems.hex_bc.hex_c6.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {s : ℂ} {z : ι → ℂ} (hs : s ∉ convexHull ℝ (Set.range z)) :
    (s, z) ∈ carlsonResolventDomain :=
  fun _ hu => sub_carlsonAffineForm_ne_zero hs hu
end DirichletTransform
