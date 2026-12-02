-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.ss_sub_ssgt0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:04.712177+00:00
-- url     : https://prove2.me/submissions/e7fb2f3a-6eca-4f41-8c3b-b28870f6746e

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Theorems.hex_c5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_sign_of_bdd
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) {P : Frame X.Ψ r → ℂ}
    (hP : P ∈ X.SS la) : P ∈ X.SSgt la 0 := by
  refine ⟨hP, ?_⟩
  intro ξ hξ ν hν x hx
  by_contra hne
  have hpos : ∀ τ, 0 ≤ ν τ := BoundedSectionAlgebra.sign_of_bdd (X := X) moderateCoefficientPositivity_holds hP.1 hξ ν hx hne
  have hsum : ∑ τ, ν τ = 0 := le_antisymm hν (Finset.sum_nonneg fun τ _ => hpos τ)
  have hz : ν = 0 := by
    funext τ
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hpos τ)).1 hsum τ (Finset.mem_univ τ)
  subst hz
  exact hne (hP.2 ξ hξ x hx)
end ReciprocityTheory.ChartRestriction.G.AR.Up
