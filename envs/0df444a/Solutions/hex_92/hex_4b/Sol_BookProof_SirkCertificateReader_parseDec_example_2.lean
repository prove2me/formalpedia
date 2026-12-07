-- Prove2me | solution 2 for BookProof.SirkCertificateReader.parseDec_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:46.638682+00:00
-- url     : https://prove2.me/submissions/11b34538-595d-405b-8ecd-b69fdf0021b3

-- Generated from ChapterSirkCertificateReader.lean — theorem BookProof.SirkCertificateReader.parseDec_example
import Mathlib
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
open BookProof.SirkCertificateReader









open BookProof.SirkCertifiedGap
theorem solution : parseDec "1.9875".toList = some ⟨19875, 4⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
