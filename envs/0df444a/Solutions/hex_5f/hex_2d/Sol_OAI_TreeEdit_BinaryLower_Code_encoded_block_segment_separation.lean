-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.Code.encoded_block_segment_separation
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:23:42.912683+00:00
-- url     : https://prove2.me/submissions/851a78ad-de10-4c41-9c2d-197b8f2f2e36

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
import Definitions.hex_82.hex_c3.Def_OAI_Combinatorics_BinaryEdit_CodeAdditive
import Definitions.hex_54.hex_91.Def_OAI_Combinatorics_BinaryEdit_MatchingSpanBudget
import Definitions.hex_78.hex_c2.Def_OAI_Combinatorics_BinaryEdit_MatchingSegments
import Definitions.hex_25.hex_b9.Def_OAI_Combinatorics_BinaryEdit_UnequalSegments

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code
universe u v
theorem h49_enc_window {α : Type u} {β : Type v} {P : ℕ} (c : α → Word β P) :
    ∀ (x : List α) (b : ℕ) (hb : b < x.length) (i' a : ℕ), i' + a ≤ P →
    ((encode c x).drop (b*P+i')).take a = ((c (x[b])).val.drop i').take a := by
  intro x
  induction x with
  | nil => intro b hb; simp at hb
  | cons h t ih =>
    intro b hb i' a hia
    have hl : (c h).val.length = P := (c h).2
    have he : encode c (h :: t) = (c h).val ++ encode c t := by simp [encode]
    rw [he]
    rcases b with _ | b
    · simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    · simp only [List.getElem_cons_succ]
      rw [show (b+1)*P + i' = (c h).val.length + (b*P + i') by rw [hl]; ring, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih b (by simp at hb; omega) i' a hia

theorem solution {α : Type u} {β : Type v}
    {M P a₀ : ℕ} (c : α → Word β P)
    (hsep : ∀ k l : α, k ≠ l → ∀ a i j : ℕ, a₀ ≤ a →
      i + a ≤ P → j + a ≤ P →
      100 * lcs (((c k).val.drop i).take a) (((c l).val.drop j).take a) ≤ 99 * a)
    (x y : List α) (hx : x.length = M) (hy : y.length = M) :
    BlockSegmentSeparation (encodedBit c x hx) (encodedBit c y hy)
      (fun b => x[b.1]? ≠ y[b.2]?) a₀ := by
  intro b hbad hb1 hb2 i j a hi1 hi2 hj1 hj2 ha w hwx hwy
  rw [ofFn_encodedBit] at hwx hwy
  have hxl : b.1 < x.length := by omega
  have hyl : b.2 < y.length := by omega
  have hne : x[b.1] ≠ y[b.2] := by
    intro h; apply hbad
    rw [List.getElem?_eq_getElem hxl, List.getElem?_eq_getElem hyl, h]
  obtain ⟨i', rfl⟩ : ∃ i', i = b.1 * P + i' := ⟨i - b.1 * P, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = b.2 * P + j' := ⟨j - b.2 * P, by omega⟩
  have hi' : i' + a ≤ P := by nlinarith
  have hj' : j' + a ≤ P := by nlinarith
  rw [h49_enc_window c x b.1 hxl i' a hi'] at hwx
  rw [h49_enc_window c y b.2 hyl j' a hj'] at hwy
  have := hsep _ _ hne a i' j' ha hi' hj'
  have hw := length_le_lcs hwx hwy
  omega

