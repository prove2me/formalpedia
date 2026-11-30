-- Prove2me | solution 1 for GlobalTheory.FlagMod.tanPull_lieBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:22.406157+00:00
-- url     : https://prove2.me/submissions/5ece42db-883e-429f-82ac-677d7c817d65

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_11.hex_27.Thm_GlobalTheory_FlagMod_tanPull_left
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_FlagMod_tan_ext_left
import Theorems.hex_01.hex_cb.Thm_GlobalTheory_FlagMod_dualMap_comp
import Theorems.hex_d2.hex_22.Thm_GlobalTheory_FlagMod_lieBasis_left
import Theorems.hex_f5.hex_0c.Thm_Formalism_L2_Pj_dualMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod
theorem _root_.solution (M : MChart Y) (φ : S →+* S') {x : Sp S ⟶ Y.X} {x' : Sp S' ⟶ Y.X} (e : spMap φ ≫ x = x')
    (h : ⊤ ≤ x ⁻¹ᵁ M.U) (h' : ⊤ ≤ x' ⁻¹ᵁ M.U) (j : Fin M.n) :
    tanPull φ e (lieBasis M x h j) = lieBasis M x' h' j := by
  subst e
  apply tan_ext_left
  rw [tanPull_left, lieBasis_left, lieBasis_left, ev_spMap φ x M.U h, dualMap_comp, ← spMap_comp', Category.assoc]
end GlobalTheory.FlagMod
