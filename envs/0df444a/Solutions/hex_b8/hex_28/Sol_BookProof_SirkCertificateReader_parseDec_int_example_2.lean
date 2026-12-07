-- Prove2me | solution 2 for BookProof.SirkCertificateReader.parseDec_int_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:30.06899+00:00
-- url     : https://prove2.me/submissions/4667f9d3-af26-4cc3-8194-cf529d8ac8cc

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_int_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "7".toList = some ⟨7, 0⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
