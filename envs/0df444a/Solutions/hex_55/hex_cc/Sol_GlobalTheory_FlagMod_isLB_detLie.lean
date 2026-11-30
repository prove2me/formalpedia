-- Prove2me | solution 1 for GlobalTheory.FlagMod.isLB_detLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:31:49.034136+00:00
-- url     : https://prove2.me/submissions/d1565545-9580-4207-b93b-43ac4ba54d5c

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_FlagMod_isLB_of_ev
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_FlagMod_ev_detChg_mul
import Theorems.hex_09.hex_a1.Thm_GlobalTheory_FlagMod_exists_gChart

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
variable {S : Type} [CommRing S]
variable (Y)
variable {Y}
namespace GlobalTheory.FlagMod
theorem _root_.solution [IsNoetherianRing O] (hP : PushInvertible Y.t.G Y.t.PP.L) : (detLie Y).IsLB :=
  isLB_of_ev _ (eq_top_iff.2 fun x _ => (exists_gChart hP x).elim fun M hM =>
      TopologicalSpace.Opens.mem_iSup.2 ⟨M.toMChart, hM⟩)
    fun i j k _ _ z => ev_detChg_mul i j k z
end GlobalTheory.FlagMod
