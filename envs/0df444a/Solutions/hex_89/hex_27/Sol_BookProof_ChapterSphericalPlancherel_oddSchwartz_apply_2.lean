-- Prove2me | solution 2 for BookProof.ChapterSphericalPlancherel.oddSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:16.002971+00:00
-- url     : https://prove2.me/submissions/e59c3db7-3809-4c48-a13e-1a0f69ddf81b

-- Generated from ChapterSphericalPlancherel.lean — theorem BookProof.ChapterSphericalPlancherel.oddSchwartz_apply
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
import Mathlib
import Definitions.hex_d4.hex_6d.Def_ChapterSphericalPlancherel
open BookProof.ChapterSphericalPlancherel



open MeasureTheory Set Real SchwartzMap
open scoped FourierTransform ContDiff
open BookProof.ChapterSphericalBessel
theorem solution (x : ℝ) : oddSchwartz x = oddBump x := by 
  rfl
