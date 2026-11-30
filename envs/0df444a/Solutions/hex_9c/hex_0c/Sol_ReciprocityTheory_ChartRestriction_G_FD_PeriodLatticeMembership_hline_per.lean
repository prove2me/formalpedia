-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership.hline_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:58:16.241944+00:00
-- url     : https://prove2.me/submissions/62e24761-ea10-4e63-abf7-66db05c4aeca

import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_a5.hex_c3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourMul
import Definitions.hex_46.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionOfSubCoefficients
import Theorems.hex_18.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_flow_mem_of_tube
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates.Y
  ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
  ReciprocityTheory.ChartRestriction.G.FD.RealEmbeddingCharacters
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
variable {X}
namespace ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
theorem _root_.solution {la : Wt X.Ψ r} {P : Frame X.Ψ r → ℂ} (hP : X.IsSec la P) {ξ : Fin r → E}
    (hξ : X.IsIso ξ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (ω : Fin (Fintype.card X.Ψ) → X.Ψ → ℝ)
    (hωp : ∀ j, ω j ∈ X.periods la) :
    ∀ s ∈ tube (Fintype.card X.Ψ) (Om ξ x ω), ∀ n : Fin (Fintype.card X.Ψ) → ℤ,
      hline X P ξ x ω (s + fun k => (n k : ℂ)) = hline X P ξ x ω s := by
  intro s hs n
  set p : X.Ψ → ℝ := ∑ j, (n j : ℤ) • ω j with hpdef
  have hp : p ∈ X.periods la :=
    AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hωp j) _
  have hσ : (fun τ => ∑ j, (s + fun k => (n k : ℂ)) j * (ω j τ : ℂ)) =
      cR X p + fun τ => ∑ j, s j * (ω j τ : ℂ) := by
    funext τ
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, cR, hpdef, Finset.sum_apply,
      Pi.smul_apply]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  unfold hline
  rw [hσ, ← flow_flow X hξ.2.1]
  exact sec_periodic X la P hP hξ.1 hξ.2.1 hp _ (flow_mem_of_tube hξ.2.1 hx ω hs)
end ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
