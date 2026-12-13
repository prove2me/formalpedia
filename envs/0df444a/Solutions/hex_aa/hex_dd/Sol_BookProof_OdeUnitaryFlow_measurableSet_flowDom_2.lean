-- Prove2me | solution 2 for BookProof.OdeUnitaryFlow.measurableSet_flowDom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.138049+00:00
-- url     : https://prove2.me/submissions/f8f9d3a8-a5f5-4791-98ce-5c902a3337bd

-- Generated from ChapterOdeUnitaryFlow.lean — theorem BookProof.OdeUnitaryFlow.measurableSet_flowDom
import Mathlib
import Definitions.hex_d8.hex_3b.Def_ChapterOdeUnitaryFlow
open BookProof.OdeUnitaryFlow



open MeasureTheory Filter Set
open scoped Topology ENNReal
theorem solution (t : ℝ) : MeasurableSet (flowDom t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold flowDom; first | fun_prop | continuity | measurability | simp_all | aesop)
