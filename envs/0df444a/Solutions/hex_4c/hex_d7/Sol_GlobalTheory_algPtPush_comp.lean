-- Prove2me | solution 1 for GlobalTheory.algPtPush_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:52:29.001167+00:00
-- url     : https://prove2.me/submissions/30d9629f-58f7-4d65-91da-8e564a373463

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_bf.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionIffPullback
import Theorems.hex_c3.hex_3e.Thm_GlobalTheory_algPtPush_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {G : Over X0} {G' : Over (Sp S)}
  [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
namespace GlobalTheory
theorem _root_.solution (h : IsGrpPullback G' G x0 φ) {A : Type} [CommRing A] [Algebra S A]
    (u' : G' ⟶ G') (u : G ⟶ G) (e : u'.left ≫ φ = φ ≫ u.left) (a : overAt (𝟙 (Sp S)) A ⟶ G') :
    algPtPush h A (a ≫ u') = algPtPush h A a ≫ u :=
  Over.OverMorphism.ext ((algPtPush_left h A _).trans ((Category.assoc a.left u'.left φ).trans
    ((congrArg (fun q => a.left ≫ q) e).trans ((Category.assoc a.left φ u.left).symm.trans
      (congrArg (fun q => q ≫ u.left) (algPtPush_left h A a).symm)))))
end GlobalTheory
