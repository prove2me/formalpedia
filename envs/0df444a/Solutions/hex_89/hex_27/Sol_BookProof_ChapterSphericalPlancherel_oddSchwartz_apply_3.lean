-- Prove2me | solution 3 for BookProof.ChapterSphericalPlancherel.oddSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:18.92755+00:00
-- url     : https://prove2.me/submissions/1cac29d8-8d24-4cfe-98a7-f0a0ecf3a212

-- Generated from ChapterSphericalPlancherel.lean — theorem BookProof.ChapterSphericalPlancherel.oddSchwartz_apply
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
import Mathlib
import Definitions.hex_d4.hex_6d.Def_ChapterSphericalPlancherel
open BookProof.ChapterSphericalPlancherel



open MeasureTheory Set Real SchwartzMap
open scoped FourierTransform ContDiff
open BookProof.ChapterSphericalBessel
theorem solution (x : ℝ) : oddSchwartz x = oddBump x := by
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
  | (try unfold oddSchwartz; try unfold oddBump; first | rfl | simp_all | ring | omega | grind | aesop)
