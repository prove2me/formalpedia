-- Prove2me | solution 1 for traceNorm_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:34:17.769683+00:00
-- url     : https://prove2.me/submissions/2c856c98-d272-415b-b3ee-119b80923619

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem solution (T : E →L[ℂ] E) : traceNorm (-T) = traceNorm T := by
  simp [traceNorm, inner_neg_right]
