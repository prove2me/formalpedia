-- Prove2me | solution 2 for BookProof.SirkCertificateReader.parseDec_reject
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:25.039504+00:00
-- url     : https://prove2.me/submissions/c5d0b8f3-f160-4c98-a772-ec219c7ef04a

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_reject
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "NaN".toList = none := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
