-- Prove2me | solution 1 for DirichletTransform.mem_carlsonIntegralNodeDomain_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:47.682462+00:00
-- url     : https://prove2.me/submissions/df30ed3f-38d2-44b3-9eb3-219974e5140a

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_59.hex_75.Thm_DirichletTransform_mem_convexHull_range_iff_carlsonAffineForm


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {D : Set ℂ} {z : ι → ℂ} :
    z ∈ carlsonIntegralNodeDomain D ↔
      ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, carlsonAffineForm z u ∈ D := by
  constructor
  · exact fun hz u hu => hz (carlsonAffineForm_mem_convexHull z hu)
  · intro hz x hx
    obtain ⟨u, rfl⟩ := (mem_convexHull_range_iff_carlsonAffineForm z x).mp hx
    exact hz u.coordinates u.coordinates_mem
end DirichletTransform
