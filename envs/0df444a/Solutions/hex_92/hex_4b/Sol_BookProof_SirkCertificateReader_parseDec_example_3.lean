-- Prove2me | solution 3 for BookProof.SirkCertificateReader.parseDec_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:16.310584+00:00
-- url     : https://prove2.me/submissions/ac0045ef-e980-4c63-8f1c-3cf9a1c08419

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "1.9875".toList = some ⟨19875, 4⟩ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold parseDec; try unfold toList; try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
