-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model.num_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:58.859639+00:00
-- url     : https://prove2.me/submissions/f9c21da6-c4e2-4672-80a8-d369d52715e8

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_72.hex_38.Thm_GlobalTheory_Diag_PG_Model_charpoly_eq_of_isIso
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_Diag_PG_Model_twoPow_mul_twoPow
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_Diag_PG_Model_twoPow_rpow_of_mul_eq
import Theorems.hex_33.hex_c5.Thm_GlobalTheory_Diag_PG_Model_twoPow_rpow_le
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_Diag_PG_Model_twoPow_le_rpow
import Theorems.hex_99.hex_b0.Thm_GlobalTheory_Diag_PG_Model_twoPow_le_exp
import Theorems.hex_62.hex_e7.Thm_GlobalTheory_Diag_PG_Model_log_le_of_le_P
import Theorems.hex_20.hex_de.Thm_GlobalTheory_Diag_PG_Model_one_le_P
import Theorems.hex_95.hex_f5.Thm_GlobalTheory_Diag_PG_Model_L_small
import Theorems.hex_95.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_L_small
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_9c.hex_ef.Thm_GlobalTheory_Diag_PG_Wit_log_le_of_le_P
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_exp
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_rpow
import Theorems.hex_41.hex_82.Thm_GlobalTheory_Diag_PG_Wit_twoPow_mul_twoPow
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_le
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_ce.hex_3d.Thm_GlobalTheory_Hk_RealChar_a_le
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Model
theorem _root_.solution : Num R0 (P 2800) (1 / 200) 1 9 where
  Del_pos := le_rfl
  hh := by decide
  x_ge := one_le_P _
  third := by
    rw [L_small]
    refine (twoPow_rpow_le (n := 5) (by norm_num)).trans ?_
    rw [charpoly_eq_of_isIso]; norm_num
  a_le := by
    have h4 : (4 : ℝ) = P 2 := by rw [charpoly_eq_of_isIso]; norm_num
    rw [bx, L_small, twoPow_rpow_of_mul_eq (n := 15400) (by norm_num), h4, twoPow_mul_twoPow]
    exact twoPow_le_exp (by norm_num)
  kx := by
    have h4 : 2 * (R0.k : ℝ) = P 4 := by rw [charpoly_eq_of_isIso]; show 2 * ((8 : ℕ) : ℝ) = _; norm_num
    rw [L_small, h4, twoPow_mul_twoPow]
    exact twoPow_le_exp (by norm_num)
  eta_le := by
    rw [L_small]
    refine le_trans ?_ (twoPow_le_exp (n := 6) (by norm_num))
    rw [charpoly_eq_of_isIso]; show 2 * ((2 : ℕ) : ℝ) * _ ≤ _; norm_num
  kDel := by
    rw [L_small]
    refine le_trans ?_ (twoPow_le_exp (n := 6) (by norm_num))
    rw [charpoly_eq_of_isIso]; show 4 * ((8 : ℕ) : ℝ) * _ ≤ _; norm_num
  eta_log := by
    have h1 : 2 * (R0.m : ℝ) * ((9 : ℕ) : ℝ) = 36 := by show 2 * ((2 : ℕ) : ℝ) * _ = _; norm_num
    rw [h1]
    refine (log_le_of_le_P (n := 6) (by norm_num) (by rw [charpoly_eq_of_isIso]; norm_num)).trans ?_
    refine le_trans ?_ (twoPow_le_rpow (n := 3) (by norm_num))
    rw [charpoly_eq_of_isIso]; norm_num
end GlobalTheory.Diag.PG.Model
