-- Prove2me | solution 1 for GlobalTheory.ActionLimit.low_comp1_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:41.869869+00:00
-- url     : https://prove2.me/submissions/9e90dbfd-c6c9-48fd-b6c4-0236dcef0941

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ActionConvergesLadicCauchyAndStar
import Theorems.hex_cc.hex_6a.Thm_GlobalTheory_ActionLimit_low_ev_sub
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_GaugeAdjoint_const_one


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
omit [CharZero C]
namespace GlobalTheory.ActionLimit
theorem _root_.solution {D : ℕ} {w c : ℝ} {x y φ : Pt C 1 dd}
    (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ i, constantCoeff (y i) = 0)
    (h : ∀ i, Cong V D w (x i) (y i)) (hφ : ∀ i, Low V D c (φ i)) (i : Fin dd) :
    Low V D (c + w) (comp1 φ x i - comp1 φ y i) := by
  refine low_ev_sub (const_one hx) (const_one hy) (fun j s => ?_) (hφ i)
  fin_cases j
  exact h s
end GlobalTheory.ActionLimit
