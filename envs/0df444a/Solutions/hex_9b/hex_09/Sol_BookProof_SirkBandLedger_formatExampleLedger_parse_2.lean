-- Prove2me | solution 2 for BookProof.SirkBandLedger.formatExampleLedger_parse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:43.2961+00:00
-- url     : https://prove2.me/submissions/ca558c7c-3971-42fa-b19f-16e2842b2993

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
