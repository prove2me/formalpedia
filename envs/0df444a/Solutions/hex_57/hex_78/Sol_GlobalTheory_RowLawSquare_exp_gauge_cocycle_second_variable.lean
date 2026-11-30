-- Prove2me | solution 1 for GlobalTheory.RowLawSquare.exp_gauge_cocycle_second_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:05:49.870458+00:00
-- url     : https://prove2.me/submissions/18b7ecab-dd51-49f2-ac88-969c316c70b9

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_b5.hex_07.Thm_GlobalTheory_RowLawSquare_zc3
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_RowLawSquare_substPointsPowerSeries_eval_two
import Theorems.hex_86.hex_eb.Thm_P2M_GlobalTheory_RowLawSquare_sb_pt__081ed428b3ec
import Theorems.hex_22.hex_65.Thm_GlobalTheory_RowLawSquare_sb_add
import Theorems.hex_8a.hex_bb.Thm_GlobalTheory_RowLawSquare_sb_sub
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_RowLawSquare_map_self
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_RowLawSquare_FK_self
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_RowLawSquare_zc_addOf
import Theorems.hex_33.hex_c1.Thm_GlobalTheory_RowLawSquare_sb_addOf
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_RowLawSquare_sb_exp
import Theorems.hex_68.hex_4f.Thm_GlobalTheory_RowLawSquare_cc_hev
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
namespace GlobalTheory.RowLawSquare
theorem _root_.solution {a b c : Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (hc : Zc c) :
    PowerSeries.subst (sb ![a, b] Y.h + sb ![a, c] Y.h - sb ![a, law Y b c] Y.h) (PowerSeries.exp C) =
      sb ![a, b, c] Y.B.ph2 := by
  have h3 := zc3 ha hb hc
  have e := Y.gauge.ph2
  rw [FB.toK, map_self, FK_self] at e
  rw [e, sb_exp h3 (by
      rw [map_sub, map_add, cc_hev Y (zc_pt _) (zc_pt _), cc_hev Y (zc_pt _) (zc_pt _),
        cc_hev Y (zc_pt _) (zc_addOf Y _ _)]
      simp),
    sb_sub h3, sb_add h3, substPointsPowerSeries_eval_two h3 (zc_pt _) (zc_pt _), substPointsPowerSeries_eval_two h3 (zc_pt _) (zc_pt _),
    substPointsPowerSeries_eval_two h3 (zc_pt _) (zc_addOf Y _ _), sb_addOf Y h3, sb_pt' h3, sb_pt' h3, sb_pt' h3]
  rfl
end GlobalTheory.RowLawSquare
