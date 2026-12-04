-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model.small_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:39:50.215748+00:00
-- url     : https://prove2.me/submissions/7f55fe65-265f-4350-9a6b-129f5583a395

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_Diag_PG_Model_place_rows
import Theorems.hex_38.hex_10.Thm_GlobalTheory_Diag_PG_Model_rcd_rows
import Theorems.hex_72.hex_38.Thm_GlobalTheory_Diag_PG_Model_charpoly_eq_of_isIso
import Theorems.hex_2e.hex_82.Thm_GlobalTheory_Diag_PG_Model_twoPow_pos
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_Diag_PG_Model_twoPow_rpow_of_mul_eq
import Theorems.hex_20.hex_de.Thm_GlobalTheory_Diag_PG_Model_one_le_P
import Theorems.hex_5b.hex_88.Thm_GlobalTheory_Diag_PG_Model_num_small
import Theorems.hex_e8.hex_66.Thm_GlobalTheory_Diag_PG_Model_exists_not_top
import Theorems.hex_7d.hex_e2.Thm_GlobalTheory_Diag_PG_Model_exists_top
import Theorems.hex_7c.hex_d9.Thm_GlobalTheory_Diag_PG_Model_gam_gt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_78.hex_ac.Thm_GlobalTheory_Diag_PG_SplitLab_of_one
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_70.hex_96.Thm_GlobalTheory_Diag_PG_Wit_exists_not_top
import Theorems.hex_cc.hex_f7.Thm_GlobalTheory_Diag_PG_Wit_exists_top
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_Diag_PG_Wit_gam_gt
import Theorems.hex_36.hex_dc.Thm_GlobalTheory_Diag_PG_Wit_num_small
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_place_rows
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_Diag_PG_Wit_rcd_rows
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_f7.hex_93.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_o_141199d5c6d3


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
theorem _root_.solution (D0 : D7) (CG : ℝ) (hC : 0 < CG) : ∃ D : D7, (∃ τ, Top D τ) ∧ (∃ τ, ¬ Top D τ) ∧
    OneScale D (P 2800) (1 / 200) 36 ∧ Nodes D (P 2800) (1 / 200) ∧ Labels D (P 2800) (1 / 200) CG := by
  have hG := gam_gt R0 hC (Real.rpow_pos_of_pos (twoPow_pos 2800) (1 / 200))
  let D := rcd H1 A1 (LocalGap.localGapOfRecord D0 H1) num_small _ hG
  obtain ⟨r1, r2⟩ := rcd_rows H1 A1 (LocalGap.localGapOfRecord D0 H1) num_small _ hG
  obtain ⟨o, n, -⟩ := place_rows D num_small rfl r1 r2
  have h1 : 2 * (D.R.m : ℝ) * ((9 : ℕ) : ℝ) = 36 := by show 2 * ((2 : ℕ) : ℝ) * _ = _; norm_num
  rw [h1] at o
  refine ⟨D, exists_top D ⟨0, Finset.mem_singleton_self _⟩, exists_not_top D, o, n,
    ⟨⟨0, Finset.mem_singleton_self _⟩, ⟨3, exampleRanks_jetIndex_bound, le_refl 50⟩, ?_, hC, fun u => Real.log_exp _⟩⟩
  have h100 : 1 ≤ P 2800 ^ ((1 : ℝ) / 200 / 100) := Real.one_le_rpow (one_le_P _) (by norm_num)
  refine SplitLab.of_one (H := H1) ?_ ?_ ?_
  rotate_left
  · rw [exampleRanks_o]; exact_mod_cast h100
  · show ((2 ^ (2 + 2) : ℕ) : ℝ) ≤ 4 * ((4 : ℕ) : ℝ) * _
    push_cast; linarith
  show _ ≤ 6
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (Real.rpow_pos_of_pos (twoPow_pos _) _).le]
  by_contra hc
  have h7 : (7 : ℝ) ≤ P 2800 ^ ((1 : ℝ) / 200 / 5) := by push_cast at hc; linarith [not_lt.1 hc]
  have h8 := pow_le_pow_left₀ (by norm_num) h7 5
  rw [← Real.rpow_natCast (P 2800 ^ _), ← Real.rpow_mul (twoPow_pos _).le, twoPow_rpow_of_mul_eq (n := 14) (by norm_num), charpoly_eq_of_isIso] at h8
  norm_num at h8
end GlobalTheory.Diag.PG.Model
