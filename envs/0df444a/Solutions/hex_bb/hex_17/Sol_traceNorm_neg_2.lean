-- Prove2me | solution 2 for traceNorm_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:45.743826+00:00
-- url     : https://prove2.me/submissions/d554edb0-44d4-4b51-9390-ca65ddd37eae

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
theorem _root_.solution (T : E →L[ℂ] E) : traceNorm (-T) = traceNorm T := by
  simp only [traceNorm, ContinuousLinearMap.neg_apply, inner_neg_right, enorm_neg]
