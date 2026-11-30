-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:50:56.504108+00:00
-- url     : https://prove2.me/submissions/01a4aa71-b890-4db8-addc-1154b807646a

module
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Theorems.hex_dc.hex_71.Thm_ProbabilityTheory_regDirichletIntegral_ofReal


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : ι → ℂ) (f : ℂ → ℂ) :
    regCarlsonDirichletAverage (fun i ↦ (b i : ℂ)) z f =
      realCarlsonDirichletAverage b z f / Gamma (∑ i, (b i : ℂ)) := by
  exact regDirichletIntegral_ofReal hb (fun u ↦ f (carlsonAffineForm z u))
end DirichletTransform
