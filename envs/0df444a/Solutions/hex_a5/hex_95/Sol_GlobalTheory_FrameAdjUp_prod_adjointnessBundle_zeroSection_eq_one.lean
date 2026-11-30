-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.prod_adjointnessBundle_zeroSection_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:09:01.64818+00:00
-- url     : https://prove2.me/submissions/8f7e4bce-0b38-43d3-a3f2-2636738fe443

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_FrameAdjUp_wl_pt
import Theorems.hex_8a.hex_90.Thm_P2M_GlobalTheory_FrameAdjUp_wl_pt__244c31cbc82b
import Theorems.hex_f8.hex_eb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cube_one_left
import Theorems.hex_a0.hex_79.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cube_one_right
import Theorems.hex_4a.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_eta_one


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
open GlobalTheory GlobalTheory.FrameAdjUp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {B B' : Scheme.{0}} {t : SAB H B} {t' : SAB H B'} {f : B' ⟶ B} (mp : SABMap t' t f)
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution (a : 𝓞 E) {U : Type} [CommGroup U] (h : ((𝟙_ (Over B)).left ⟶ t.G.left) → U) :
    ∏ k, h ((GermB.zz t).left ≫ adφ t a k) ^ adε k = 1 := by
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, wl_pt, wl_pt', zpow_neg, Finset.prod_inv_distrib,
    GermB.eta_one]
  rw [GermB.cube_one_left t (fun p => h p.left), GermB.cube_one_right t (fun p => h p.left), inv_one, _root_.mul_one]
end GlobalTheory.FrameAdjUp
