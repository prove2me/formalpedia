-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.linear_part_first_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:50.825486+00:00
-- url     : https://prove2.me/submissions/71bb617a-2d46-4a37-8528-01dad55269b4

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_47.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_aux_statement_9
import Theorems.hex_ae.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_sub
import Theorems.hex_99.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_smul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_expS
import Theorems.hex_6f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_hAB
import Theorems.hex_85.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_height_at_zero_product
import Theorems.hex_d2.hex_27.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_const_hAB
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_comp1_identity_left
import Theorems.hex_ff.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_linAct_id
import Theorems.hex_53.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zId
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_56.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_eval_points_two
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open SelfAdjointLinearTerm PartialDerivEval FirstUnitSeriesIntegrality MulLFrob
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
    (Y : FBChart C V O dd) (v : Fin dd → C) :
    zl v Y.u1 = (V.l : C) • Y.sgP v - ev (n := 1) ![mulL Y.B.G.F V.l] (Y.sgP v) := by
  have hM : ∀ i, MvPowerSeries.constantCoeff (mulL Y.B.G.F V.l i) = 0 := multiplication_constantCoeff_zero Y.B.G V.l
  have e1 : (![comp1 (mulL Y.B.G.F V.l) (pt C (n := 2) dd 0), pt C dd 1] : Fin 2 → Pt C 2 dd) =
      PAB (mulL Y.B.G.F V.l) (pt C (n := 1) dd 0) := by
    unfold PAB
    rw [comp1_identity_left]
  have e2 : ev (PAB (pt C (n := 1) dd 0) (pt C (n := 1) dd 0)) Y.h = Y.h := by
    unfold PAB
    rw [comp1_identity_left, comp1_identity_left, PartialDerivEval.eval_points_two]
  have e3 : ev (n := 2) ![comp1 (mulL Y.B.G.F V.l) (pt C (n := 2) dd 0), pt C dd 1] Y.h - (V.l : C) • Y.h =
      ev (PAB (mulL Y.B.G.F V.l) (pt C (n := 1) dd 0)) Y.h -
        (V.l : C) • ev (PAB (pt C (n := 1) dd 0) (pt C (n := 1) dd 0)) Y.h := by
    rw [e1, e2]
  unfold FBChart.u1
  rw [e3, zl_expS v
      (by rw [map_sub, const_hAB Y hM zId, MvPowerSeries.smul_eq_C_mul, map_mul, const_hAB Y zId zId, mul_zero,
        sub_zero])
      (by rw [ev_sub aux_statement_9, height_at_zero_product Y hM zId, MvPowerSeries.smul_eq_C_mul, ev_mul aux_statement_9, height_at_zero_product Y zId zId, mul_zero,
        sub_zero]),
    zl_sub, zl_smul, zl_hAB Y hM zId, zl_hAB Y zId zId, linAct_id, germEval_oneStandardPoint_self, smul_neg]
  ring
end Formalism.L2.FormalSeriesBounds
