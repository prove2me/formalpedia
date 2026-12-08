-- Prove2me | solution 3 for BookProof.SirkCertificateReader.parseDec_reject
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:41.78301+00:00
-- url     : https://prove2.me/submissions/a9a96de6-5a69-40ae-b4b3-2aaeea465893

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_reject
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "NaN".toList = none := by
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
  | (try unfold parseDec; try unfold NaN; try unfold toList; first | rfl | ring | abel | norm_num | simp_all | grind)
