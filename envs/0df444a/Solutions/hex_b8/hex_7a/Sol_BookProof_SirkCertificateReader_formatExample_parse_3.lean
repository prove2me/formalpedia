-- Prove2me | solution 3 for BookProof.SirkCertificateReader.formatExample_parse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:23.547481+00:00
-- url     : https://prove2.me/submissions/8ad8e7c3-adb0-47bc-838a-792ccd338902

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.formatExample_parse
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap




































variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution : parseCertificate formatExampleNdjson = some formatExampleData := by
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
  | (try unfold parseCertificate; try unfold formatExampleNdjson; try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
