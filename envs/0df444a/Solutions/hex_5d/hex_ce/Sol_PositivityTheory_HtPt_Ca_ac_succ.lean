-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.ac_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:06:43.693647+00:00
-- url     : https://prove2.me/submissions/6756d4ee-db4c-4b28-a6a9-c3687779598b

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_10.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CaNfold
import Theorems.hex_42.hex_e0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac_add
import Theorems.hex_f6.hex_d8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd ReciprocityTheory.ChartRestriction.G.DVR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
variable [StarRing (𝓞 E)] {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d : ℕ} (g : GermAt t x d) {m k : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (n : ℕ) (u : Q S d k) :
    ac (AQ g.B.A ((n + 1 : ℕ) : 𝓞 E)) u = op (FQ g.B.G) (ac (AQ g.B.A (n : 𝓞 E)) u) u := by
  rw [Nat.cast_succ, ac_add, ac_one]
end PositivityTheory.HtPt.Ca
