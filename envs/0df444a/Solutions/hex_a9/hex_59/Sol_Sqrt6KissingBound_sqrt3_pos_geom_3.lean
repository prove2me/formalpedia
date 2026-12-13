-- Prove2me | solution 3 for Sqrt6KissingBound.sqrt3_pos_geom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:29:22.311512+00:00
-- url     : https://prove2.me/submissions/482d5ab4-c209-4692-bdaa-47d6dd6253de

import Mathlib
import Definitions.hex_06.hex_d5.Def_Sqrt6KissingBound_Geometry
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem solution : 0 < s3 := by
  try intros
  first
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
