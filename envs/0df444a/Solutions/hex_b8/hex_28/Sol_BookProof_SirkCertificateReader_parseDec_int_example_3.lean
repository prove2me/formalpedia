-- Prove2me | solution 3 for BookProof.SirkCertificateReader.parseDec_int_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:55.02855+00:00
-- url     : https://prove2.me/submissions/64671cc6-8e23-48c6-b4e1-e063b05e2d67

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_int_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "7".toList = some ⟨7, 0⟩ := by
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
