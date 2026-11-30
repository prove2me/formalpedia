-- Prove2me | solution 1 for GlobalTheory.ActionLimit.act_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T05:34:06.89997+00:00
-- url     : https://prove2.me/submissions/51df0351-98cb-4880-8f31-d32255788ce1

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ActionConvergesLadicCauchyAndStar
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_ActionLimit_lg_const
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_GaugeAdjoint_const_one
import Theorems.hex_8e.hex_b9.Thm_GlobalTheory_GaugeAdjoint_ev_ev_one
import Theorems.hex_e7.hex_76.Thm_GlobalTheory_GaugeAdjoint_ev_pt
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ActionLimit
open MvPowerSeries GlobalTheory.GaugeAdjoint
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
namespace GlobalTheory.ActionLimit
theorem _root_.solution (a : O) : Y.B.A.act a = comp1 Y.ex (logAct Y a) := by
  funext i
  have ha := const_one (Y.B.A.const a)
  have h := congrArg (ev (n := 1) ![Y.B.A.act a]) (congrFun Y.ex_lg i)
  rw [comp1, ev_ev_one (lg_const Y) ha, ev_pt ha] at h
  exact h.symm
end GlobalTheory.ActionLimit
