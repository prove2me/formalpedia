-- Prove2me | solution 2 for BookProof.NavierStokesFlow.Carleman.linearFullData_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:05.096481+00:00
-- url     : https://prove2.me/submissions/59cdff98-8630-4f1a-8449-04c19701bd13

-- Generated from ChapterNavierStokesCarleman.lean — theorem BookProof.NavierStokesFlow.Carleman.linearFullData_eq
import Mathlib
import Definitions.hex_55.hex_73.Def_ChapterNavierStokesCarleman
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.JacobiDeficiency
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.Carleman


open scoped ENNReal



open LpNat DiagonalEsa FullEsa
theorem solution : linearFullData = halfLineFullData linearMode 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
