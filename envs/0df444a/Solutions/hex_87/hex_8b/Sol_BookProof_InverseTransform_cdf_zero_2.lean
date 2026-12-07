-- Prove2me | solution 2 for BookProof.InverseTransform.cdf_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:31.653493+00:00
-- url     : https://prove2.me/submissions/0050eb09-ede0-4c2d-8ec0-9d0e220d2933

-- Generated from ChapterInverseTransform.lean — theorem BookProof.InverseTransform.cdf_zero
import Mathlib
import Definitions.hex_99.hex_c0.Def_ChapterInverseTransform
open BookProof.InverseTransform



open MeasureTheory Set Function

variable {n : ℕ} (p : ℕ → ℝ)
theorem solution : cdf p 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
