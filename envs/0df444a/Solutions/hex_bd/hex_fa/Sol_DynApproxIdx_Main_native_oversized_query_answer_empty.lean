-- Prove2me | solution 1 for DynApproxIdx.Main.native_oversized_query_answer_empty
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:11:16.194575+00:00
-- url     : https://prove2.me/submissions/6108d4b9-2971-4dc6-82cc-171c2620fda5

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_c0.hex_ad.Thm_DynApproxIdx_Main_no_hamming_occurrence_of_long_pattern
import Theorems.hex_8d.hex_b2.Thm_DynApproxIdx_Main_native_edit_occurrence_empty_of_long_pattern

theorem solution : ∀ (k : ℕ) (P T : List ℕ) (κ : DynApproxIdx.Main.QKind),
    (κ = .oneH ∨ κ = .allH → T.length < P.length) →
    (κ = .oneE ∨ κ = .allE → T.length + k < P.length) →
    DynApproxIdx.Main.AnswerOK k P T [] κ := by
  intro k P T κ hH hE
  open DynApproxIdx.Main PMEdits.Main in
  cases κ with
  | oneH =>
      have h := no_hamming_occurrence_of_long_pattern k P T (hH (Or.inl rfl))
      simpa [AnswerOK, h]
  | allH =>
      have h := no_hamming_occurrence_of_long_pattern k P T (hH (Or.inr rfl))
      simpa [AnswerOK, h]
  | oneE =>
      have h := native_edit_occurrence_empty_of_long_pattern k P T (hE (Or.inl rfl))
      simpa [AnswerOK, h]
  | allE =>
      have h := native_edit_occurrence_empty_of_long_pattern k P T (hE (Or.inr rfl))
      simpa [AnswerOK, h]
