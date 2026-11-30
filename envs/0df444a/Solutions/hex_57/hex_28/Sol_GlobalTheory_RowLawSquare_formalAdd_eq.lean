-- Prove2me | solution 1 for GlobalTheory.RowLawSquare.formalAdd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:13:25.848023+00:00
-- url     : https://prove2.me/submissions/0a3a2871-eb10-4818-a539-330297fed48a

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Theorems.hex_43.hex_c3.Thm_GlobalTheory_RowLawSquare_cc_sb
import Theorems.hex_0c.hex_4d.Thm_GlobalTheory_RowLawSquare_zc1
import Theorems.hex_76.hex_11.Thm_GlobalTheory_RowLawSquare_zc_lg
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law
import Theorems.hex_37.hex_36.Thm_GlobalTheory_RowLawSquare_lg_law
import Theorems.hex_54.hex_fa.Thm_GlobalTheory_RowLawSquare_ex_lg
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_col
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_RowLawSquare_subst_lg
import Theorems.hex_6d.hex_9a.Thm_GlobalTheory_RowLawSquare_subst_ex
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowLawSquare
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {τ : Type}
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace GlobalTheory.RowLawSquare
theorem _root_.solution {a b : Fin 2 × Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (x : Fin 2 × Fin dd) :
    addP (Y.rawSelf p) a b x = law Y (colOf a x.1) (colOf b x.1) x.2 := by
  unfold addP
  simp only [subst_lg Y p ha, subst_lg Y p hb, lg_law Y (zc_col ha _) (zc_col hb _)]
  rw [subst_ex Y p fun y => cc_sb (zc1 (zc_law Y (zc_col ha _) (zc_col hb _))) (zc_lg Y _)]
  exact ex_lg Y (zc_law Y (zc_col ha _) (zc_col hb _)) _
end GlobalTheory.RowLawSquare
