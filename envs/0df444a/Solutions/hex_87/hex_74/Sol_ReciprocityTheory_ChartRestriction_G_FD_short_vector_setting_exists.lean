-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.short_vector_setting_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:21.009966+00:00
-- url     : https://prove2.me/submissions/ba6cc2d2-9333-4b1e-b2c7-a596cc044a3d

import Definitions.hex_a2.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankEqTwoMulHalfDegree
import Definitions.hex_7e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientDecay
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_c3.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentVectorEqSmulComponent
import Theorems.hex_f6.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_FD_unipotent_vector_eq_smul_component
import Theorems.hex_e5.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_orthogonal_component_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution {r : ℕ} (X : DataX E r) {la : Wt X.Ψ r} {P : Frame X.Ψ r → ℂ} {ξ : Fin r → E}
    {ν : X.Ψ → ℝ} {c1 w : ℝ} {z0 : Frame X.Ψ r} (hH : ShortVectorHypotheses X la P ξ ν c1 w z0) {x : Fin r → E}
    (hxL : x ∈ X.L') (hxξ : herm X.Gm x ξ = 0) (hxx : herm X.Gm x x = 0) (hxE : ∀ e : E, x ≠ e • ξ) :
    ∃ a, IsotropicFlowSetting X la P ξ ν c1 w z0 x a := by
  have hξ0 : ξ ≠ 0 := hH.2.2.1.2.2
  have hune : ∀ τ, X.ucomp z0 ξ (X.embV x) τ ≠ 0 := X.toData.orthogonal_component_ne_zero z0 hξ0 hxE
  obtain ⟨K, hK⟩ : ∃ K : X.Ψ → ℂ, ∀ τ,
      K τ = ((Real.sqrt (X.c τ * X.maj z0 τ (X.ucomp z0 ξ (X.embV x) τ)))⁻¹ : ℂ) := ⟨_, fun _ => rfl⟩
  refine ⟨fun τ => ![-(K τ * (X.Hf z0 τ (Data.emb τ.1 x) (Data.emb τ.1 ξ) /
      X.Hf z0 τ (Data.emb τ.1 ξ) (Data.emb τ.1 ξ))), K τ / (X.NC : ℂ)],
    hH, hxL, hxξ, hxx, hxE, hune, fun τ => ?_⟩
  rw [← hK τ]
  exact unipotent_vector_eq_smul_component X z0 ξ x τ (K τ) _ rfl
end ReciprocityTheory.ChartRestriction.G.FD
