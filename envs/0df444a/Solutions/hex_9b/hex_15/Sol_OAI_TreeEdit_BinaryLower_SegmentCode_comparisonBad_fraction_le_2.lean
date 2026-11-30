-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.SegmentCode.comparisonBad_fraction_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T21:01:16.35972+00:00
-- url     : https://prove2.me/submissions/e58a22ce-cf63-4e4c-8671-2a2468516865

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/SegmentCode.lean:L50-L78
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.SegmentCode.comparisonBad_fraction_le. The node keeps its source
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
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode
import Theorems.hex_46.hex_ae.Thm_OAI_TreeEdit_BinaryLower_RandomMatching_segmentMatchingEvent_fraction_le
import Theorems.hex_4d.hex_95.Thm_OAI_TreeEdit_BinaryLower_SegmentCode_nearly_full_matching_bound

-- ---- from OAI.Combinatorics.BinaryEdit.SegmentCode ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

/-!
Finite probabilistic construction of a codebook simultaneously separating every
long segment of every pair of differently labelled blocks. Counting is done on
all Boolean codebooks, so no randomness or existence hypothesis is retained.
-/

namespace TreeEdit.BinaryLower.SegmentCode

open RandomMatching CodeUnionBound

theorem window_injective {P : ℕ} (a i : ℕ) (h : i+a ≤ P) :
    Function.Injective (window a i h) := by
  intro t u he
  apply Fin.ext
  have he' := congrArg Fin.val he
  dsimp [window] at he'
  omega

/-- Each valid comparison has exponentially small bad-event frequency. -/
theorem comparisonBad_fraction_le {K P : ℕ} (a₀ : ℕ)
    (t : SegmentComparison K (P+1)) :
    ((comparisonBad a₀ t).card : ℝ) / Fintype.card (Fin K → Fin P → Bool) ≤
      (9/10 : ℝ)^a₀ := by
  classical
  rcases t with ⟨k, l, a, i, j⟩
  dsimp only [comparisonBad]
  split_ifs with h
  · have hc : Fintype.card (Fin K → Fin P → Bool) = 2^(K*P) := by
      simp [← pow_mul, Nat.mul_comm]
    rw [hc]
    push_cast
    have hs : a.val-a.val/100 ≤ a.val := Nat.sub_le _ _
    have hlarge : 99*a.val ≤ 100*(a.val-a.val/100) := by omega
    have hbin := nearly_full_matching_bound a.val (a.val-a.val/100) hs hlarge
    have hbin' : ((a.val.choose (a.val-a.val/100) : ℝ)^2) /
        (2 : ℝ)^(a.val-a.val/100) ≤ (9/10 : ℝ)^a.val := by
      simpa only [div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow] using hbin
    calc
      _ ≤ ((a.val.choose (a.val-a.val/100) : ℝ)^2) /
          (2 : ℝ)^(a.val-a.val/100) :=
        segmentMatchingEvent_fraction_le k l h.1 _ _
          (window_injective _ _ _) hs
      _ ≤ (9/10 : ℝ)^a.val := hbin'
      _ ≤ (9/10 : ℝ)^a₀ := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.2.1
  · simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end TreeEdit.BinaryLower.SegmentCode

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.SegmentCode
open RandomMatching CodeUnionBound


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.SegmentCode.comparisonBad_fraction_le := @_root_.OAI.TreeEdit.BinaryLower.SegmentCode.comparisonBad_fraction_le
