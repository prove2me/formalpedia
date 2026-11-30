-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.Parameters.finiteLength_log_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:20:25.299291+00:00
-- url     : https://prove2.me/submissions/9729c445-be1e-4be8-be24-c97cf12fb9b4

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Parameters
theorem h49_fl_log {k : ℕ} (hk : 20 ≤ k) :
    Real.log (finiteLength (k + 1) : ℝ) ≤ 300 * (k : ℝ) ^ 2 * Real.log k := by
  have hk' : (20:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < k + 1 := by linarith
  unfold finiteLength
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have hL : Real.log 20 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  have hL2 : Real.log ((k:ℝ)+1) ≤ 2 * Real.log k := by
    have : Real.log ((k:ℝ)+1) ≤ Real.log (2 * k) := Real.log_le_log hk1 (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hL0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hl1 : 0 ≤ Real.log ((k:ℝ)+1) := Real.log_nonneg (by linarith)
  push_cast
  have e1 : (3 * ((k:ℝ) + 1)) * (Real.log 20 + Real.log ((k:ℝ)+1) + (20 * ((k:ℝ)+1)) * Real.log ((k:ℝ)+1))
      ≤ (3 * ((k:ℝ) + 1)) * (Real.log k + 2 * Real.log k + (20 * ((k:ℝ)+1)) * (2 * Real.log k)) := by
    gcongr
  have e2 : (3 * ((k:ℝ) + 1)) * (Real.log k + 2 * Real.log k + (20 * ((k:ℝ)+1)) * (2 * Real.log k))
      = (3 * ((k:ℝ) + 1) * (40 * k + 43)) * Real.log k := by ring
  have e3 : 3 * ((k:ℝ) + 1) * (40 * k + 43) ≤ 300 * (k:ℝ)^2 := by nlinarith
  calc _ ≤ _ := e1
    _ = _ := e2
    _ ≤ 300 * (k:ℝ)^2 * Real.log k := mul_le_mul_of_nonneg_right e3 hL0

theorem solution {k : ℕ} (hk : 20 ≤ k) :
    Real.log (finiteLength (k + 1) : ℝ) ≤
      300 * (k : ℝ) ^ 2 * Real.log k := by
  exact h49_fl_log hk

