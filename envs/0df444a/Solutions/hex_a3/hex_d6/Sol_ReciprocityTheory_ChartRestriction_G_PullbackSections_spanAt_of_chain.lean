-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.spanAt_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:26.963039+00:00
-- url     : https://prove2.me/submissions/0f8a81d3-a992-48fd-9fb6-e2b531505b08

import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_ef.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanGlue
import Theorems.hex_f3.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_span_eq_top_of_indepToC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
    (ka : WeightFamilies.Wt D j) {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : B.KO →+* ℂ}
    (J : B.Cusp j ka →ₛₗ[σ] W) (hJ : IndepToC J) (Sp : Submodule ℂ W) (A : Set W)
    (hmem : ∀ f, J f ∈ Sp) (hsp : Sp ≤ Submodule.span ℂ A)
    (hA : A ⊆ Submodule.span ℂ (J '' ((X.shortTh ka : Submodule (𝓞 B.KO) (B.Cusp j ka)) : Set (B.Cusp j ka)))) :
    SpanAt X ka := by
  unfold SpanAt
  apply span_eq_top_of_indepToC J hJ
  intro f
  have h1 : Submodule.span ℂ A ≤
      Submodule.span ℂ (J '' ((X.shortTh ka : Submodule (𝓞 B.KO) (B.Cusp j ka)) : Set (B.Cusp j ka))) := by
    rw [Submodule.span_le]
    exact hA
  exact h1 (hsp (hmem f))
end ReciprocityTheory.ChartRestriction.G.PullbackSections
