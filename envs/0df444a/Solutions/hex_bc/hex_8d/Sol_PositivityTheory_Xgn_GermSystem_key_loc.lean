-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.key_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:13:34.850118+00:00
-- url     : https://prove2.me/submissions/477fd15f-e2e5-47cd-b40f-f62799cfc64a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Definitions.hex_7d.hex_44.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CompListProd
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Definitions.hex_94.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdFrame
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_61.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_EqMulInversePow
import Theorems.hex_be.hex_d7.Thm_PositivityTheory_Xgn_GermSystem_lin_inv
import Theorems.hex_cc.hex_97.Thm_PositivityTheory_Xgn_GermSystem_stdLat_comp
import Theorems.hex_53.hex_98.Thm_PositivityTheory_Xgn_GermSystem_key
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S S₂ S₃ : Type} [CommRing S] [CommRing S₂] [CommRing S₃] {x : Sp S ⟶ X0} {x₂ : Sp S₂ ⟶ X0}
  {x₃ : Sp S₃ ⟶ X0} {d : ℕ}
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X0}
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hp : PowFns t) {f : S →+* Ω} {g g' : GermAt t x d}
    {g₀ gq gp : GermAt t ξ d} (h : IsBC f g gq) (h' : IsBC f g' gp) {φ ψ φ'' ψ'' : Q Ω d 1} {lam lam'' : PS Ω 2 d}
    (c : Cmp g₀ gq φ ψ lam) (c'' : Cmp g₀ gp φ'' ψ'' lam'') :
    stdLat f.range (transH φ''.1 ψ''.1 lam'') = stdLat f.range (transH φ.1 ψ.1 lam) := by
  obtain ⟨φ', ψ', lam', h1, h2⟩ := key hs hp h h' c c''
  rw [h2]
  exact stdLat_comp f lam' (lin_inv h1.c₂ h1.inv₁) _
end PositivityTheory.Xgn.GermSystem
