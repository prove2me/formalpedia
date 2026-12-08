-- Prove2me | solution 3 for BookProof.InverseTransform.cdf_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:16.618554+00:00
-- url     : https://prove2.me/submissions/b21d07fe-418a-469f-b266-213bb51eef59

-- Generated from ChapterInverseTransform.lean — theorem BookProof.InverseTransform.cdf_zero
import Mathlib
import Definitions.hex_99.hex_c0.Def_ChapterInverseTransform
open BookProof.InverseTransform



open MeasureTheory Set Function

variable {n : ℕ} (p : ℕ → ℝ)
theorem solution : cdf p 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cdf; first | rfl | simp_all | ring | omega | grind | aesop)
