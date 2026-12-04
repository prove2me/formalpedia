-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.num_coarse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:04:56.280299+00:00
-- url     : https://prove2.me/submissions/cb526cd5-aa13-4d12-aad2-b6347306292f

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_9c.hex_ef.Thm_GlobalTheory_Diag_PG_Wit_log_le_of_le_P
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_ff.hex_56.Thm_GlobalTheory_Diag_PG_Wit_L_coarse
import Theorems.hex_6c.hex_ab.Thm_GlobalTheory_Diag_PG_Wit_X_coarse
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_Diag_PG_Wit_Y_coarse
import Theorems.hex_c1.hex_cd.Thm_GlobalTheory_Diag_PG_Wit_le_exp_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution : Num R0 (P 1) 12 1 9 where
  Del_pos := le_rfl
  hh := by decide
  x_ge := one_le_P _
  third := by rw [L_coarse, X_coarse]; norm_num
  a_le := by
    rw [bx, L_coarse]
    exact le_exp_of_le 8 (by linarith [Y_coarse]) (by norm_num)
  kx := by
    rw [L_coarse, charpoly_eq_of_isIso]
    exact le_exp_of_le 5 (by show 2 * ((8 : ℕ) : ℝ) * _ ≤ _; norm_num) (by norm_num)
  eta_le := by
    rw [L_coarse]
    exact le_exp_of_le 6 (by show 2 * ((2 : ℕ) : ℝ) * _ ≤ _; norm_num) (by norm_num)
  kDel := by
    rw [L_coarse]
    exact le_exp_of_le 6 (by show 4 * ((8 : ℕ) : ℝ) * _ ≤ _; norm_num) (by norm_num)
  eta_log := by
    have h1 : 2 * (R0.m : ℝ) * ((9 : ℕ) : ℝ) = 36 := by show 2 * ((2 : ℕ) : ℝ) * _ = _; norm_num
    rw [h1, twoPow_rpow_of_mul_eq (n := 3) (by norm_num)]
    refine (log_le_of_le_P (n := 6) (by norm_num) (by rw [charpoly_eq_of_isIso]; norm_num)).trans ?_
    rw [charpoly_eq_of_isIso]; norm_num
end GlobalTheory.Diag.PG.Wit
