-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.Parameters.finiteLength_log_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:15:42.738409+00:00
-- url     : https://prove2.me/submissions/798e520e-0b3e-45b2-8103-52f898cc8578

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/FiniteParameters.lean:L25-L68
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.Parameters.finiteLength_log_succ_le. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Combinatorics.BinaryEdit.FiniteParameters ----
namespace OAI

namespace TreeEdit.BinaryLower.Parameters

lemma log_finiteLength {k : ℕ} (hk : 0 < k) :
    Real.log (finiteLength k : ℝ) =
      60 * (k : ℝ) ^ 2 * Real.log k + 3 * k * Real.log (20 * k) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  unfold finiteLength
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity : (20 : ℝ) * k ≠ 0)
    (pow_ne_zero _ hkR), Real.log_pow]
  push_cast
  ring

lemma finiteLength_log_succ_le {k : ℕ} (hk : 20 ≤ k) :
    Real.log (finiteLength (k + 1) : ℝ) ≤
      300 * (k : ℝ) ^ 2 * Real.log k := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hx : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hxk : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlogx : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log k := by
    calc
      Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) :=
        Real.log_le_log hx hxk
      _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
  have hk2 : (400 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hprod : 20 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hk2 (le_of_lt hkpos)
    nlinarith
  have hlogprod : Real.log (20 * ((k : ℝ) + 1)) ≤ 3 * Real.log k := by
    calc
      Real.log (20 * ((k : ℝ) + 1)) ≤ Real.log ((k : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hprod
      _ = 3 * Real.log k := by rw [Real.log_pow]; norm_num
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
    nlinarith
  have hterm1 : 60 * ((k : ℝ) + 1) ^ 2 * Real.log ((k : ℝ) + 1) ≤
      180 * (k : ℝ) ^ 2 * Real.log k := by
    calc
      _ ≤ 60 * ((k : ℝ) + 1) ^ 2 * (2 * Real.log k) :=
        mul_le_mul_of_nonneg_left hlogx (by positivity)
      _ ≤ 60 * ((3 / 2 : ℝ) * (k : ℝ) ^ 2) * (2 * Real.log k) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ = _ := by ring
  have hterm2 : 3 * ((k : ℝ) + 1) * Real.log (20 * ((k : ℝ) + 1)) ≤
      18 * (k : ℝ) ^ 2 * Real.log k := by
    calc
      _ ≤ 3 * ((k : ℝ) + 1) * (3 * Real.log k) :=
        mul_le_mul_of_nonneg_left hlogprod (by positivity)
      _ ≤ 18 * (k : ℝ) ^ 2 * Real.log k := by
        have := mul_le_mul_of_nonneg_right hxk hlog
        nlinarith
  rw [log_finiteLength (by omega : 0 < k + 1)]
  push_cast
  nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hlog]

end TreeEdit.BinaryLower.Parameters

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Parameters


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.Parameters.finiteLength_log_succ_le := @_root_.OAI.TreeEdit.BinaryLower.Parameters.finiteLength_log_succ_le
