-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.Gravity.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:38.554839+00:00
-- url     : https://prove2.me/submissions/8cdea5ec-4332-4fd9-8d3a-0054957df5f1

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.Gravity.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.Gravity



open Fintype
theorem solution : Fintype.card Jet = 84 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
