-- Prove2me | solution 1 for BookProof.HermiteCore.continuous_gaussW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:37.817552+00:00
-- url     : https://prove2.me/submissions/24ed5202-5191-446c-803c-0968d1f0c9d1

-- Generated from ChapterHermiteFunctions.lean — theorem BookProof.HermiteCore.continuous_gaussW
import Mathlib
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HermiteCore








open MeasureTheory Polynomial Filter Topology FourierTransform SchwartzMap

noncomputable section
theorem solution : Continuous gaussW := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gaussW; first | fun_prop | continuity | measurability | simp_all | aesop)
