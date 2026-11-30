-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.RandomMatching.segmentMatchingEvent_fraction_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:55:03.189638+00:00
-- url     : https://prove2.me/submissions/132b54dd-95d4-481d-a6fc-7367ecf8ff10

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/SegmentMatchingCount.lean:L75-L91
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.RandomMatching.segmentMatchingEvent_fraction_le. The node keeps its source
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
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Theorems.hex_66.hex_6b.Thm_OAI_TreeEdit_BinaryLower_RandomMatching_card_segmentMatchingEvent_le

-- ---- from OAI.Combinatorics.BinaryEdit.SegmentMatchingCount ----
namespace OAI

namespace TreeEdit.BinaryLower.RandomMatching

/-- The fixed-window union bound in normalized counting-measure form. -/
theorem segmentMatchingEvent_fraction_le {K P a s : ℕ}
    (i j : Fin K) (hne : i ≠ j) (u v : Fin a → Fin P)
    (hv : Function.Injective v) (hs : s ≤ a) :
    ((segmentMatchingEvent s i j u v).card : ℝ) / (2 : ℝ) ^ (K * P) ≤
      ((a.choose s : ℝ) ^ 2) / (2 : ℝ) ^ s := by
  have ha : a ≤ P := by simpa using Fintype.card_le_of_injective v hv
  have hK : 1 ≤ K := by have := i.isLt; omega
  have hsKP : s ≤ K * P := by nlinarith
  have hmul : (segmentMatchingEvent s i j u v).card * 2 ^ s ≤
      (a.choose s) ^ 2 * 2 ^ (K * P) := by
    calc
      _ ≤ ((a.choose s) ^ 2 * 2 ^ (K * P - s)) * 2 ^ s :=
        Nat.mul_le_mul_right _ (card_segmentMatchingEvent_le i j hne u v hv)
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hsKP]
  apply (div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)).2
  exact_mod_cast hmul

end TreeEdit.BinaryLower.RandomMatching

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.RandomMatching


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.RandomMatching.segmentMatchingEvent_fraction_le := @_root_.OAI.TreeEdit.BinaryLower.RandomMatching.segmentMatchingEvent_fraction_le
