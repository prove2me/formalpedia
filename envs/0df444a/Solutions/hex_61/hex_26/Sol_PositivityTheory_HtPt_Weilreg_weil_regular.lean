-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilreg.weil_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:17.248364+00:00
-- url     : https://prove2.me/submissions/934dc405-75d6-44bd-8955-4a7a2659ab2a

import Definitions.hex_dc.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilfun
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_b7.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Weilreg
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_fc.hex_40.Thm_PositivityTheory_HtPt_Weilfun_weil_fun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilreg
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ : QFGroup R T} {S : Scheme.{0}}
  {G : Over S} [GrpObj G] {y : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}
namespace PositivityTheory.HtPt.Weilreg
theorem _root_.solution : type_of% (weil_regular_of_fun @PositivityTheory.HtPt.Weilfun.weil_fun) :=
  weil_regular_of_fun @PositivityTheory.HtPt.Weilfun.weil_fun
end PositivityTheory.HtPt.Weilreg
