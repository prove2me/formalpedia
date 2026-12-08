-- Prove2me | solution 3 for BookProof.SirkBandLedger.formatExampleLedger_parse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:43:18.090583+00:00
-- url     : https://prove2.me/submissions/a13f3816-c181-4d1c-b00f-60553fbfe907

-- Generated from ChapterSirkBandLedger.lean — theorem BookProof.SirkBandLedger.formatExampleLedger_parse
import Mathlib
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.SirkBandLedger















open BookProof.SirkCertificateReader
open BookProof.BandEnclosure



































open BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs
open BookProof.YangMillsFriedrichsLimit BookProof.ChapterSirkRitzSpectrum

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]




open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs
open BookProof.HashimotoShiftInvert BookProof.FriedrichsExtension

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]






set_option maxRecDepth 10000
theorem solution :
    parseLedger formatExampleLedgerNdjson = formatExampleLedger := by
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
  | (try unfold parseLedger; try unfold formatExampleLedgerNdjson; try unfold formatExampleLedger; first | rfl | ring | abel | norm_num | simp_all | grind)
