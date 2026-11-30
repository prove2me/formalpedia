-- Prove2me | solution 1 for GlobalTheory.IntegralJets.integral_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:51:51.616806+00:00
-- url     : https://prove2.me/submissions/2f14cdb3-f0c1-47b5-b7e5-6534e0907f68

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_IntegralJets_germOf_eq
import Theorems.hex_0f.hex_cd.Thm_GlobalTheory_IntegralJets_jets
import Theorems.hex_8e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_jets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
namespace GlobalTheory.IntegralJets
theorem _root_.solution : Laws → TwistBCSpanStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegPre V) (q n : ℕ), 4 * n + 4 ≤ q → ∀ (χ : D.X) (g : ℕ) (x : ∀ m : ℕ, Chart.sp (R₀ := V) (Chart.JetR V (Fin g) m) ⟶ D.P.A), Chart.IsUnivChart D.P.A g x → ∀ τ : LB.Gen (LB.LinComb D.P.L (fun i => (x n).left ≫ D.famφB χ i) (DegPre.famε q)), τ.IsGen → ∀ a : Chart.JetR V (Fin g) n, ∃ β : D.SecB q χ, (∀ (z : (Chart.sp (R₀ := V) (Chart.JetR V (Fin g) n)).left) (J), Good D.P.L z J → sval (β) (x n).left z J = gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (Chart.JetR V (Fin g) n))).inv.hom (a)) * (val τ (𝟙 _) z J).val) := by
  intro hL hTW V _ _ _ D q n hq χ g x hx τ hτ a
  obtain ⟨β, hβ⟩ := jets hL hTW V D q n hq χ g x hx τ hτ a
  exact ⟨β, fun z J hJ => (hβ z J hJ).trans (congrArg (· * _) (germOf_eq z a))⟩
end GlobalTheory.IntegralJets
