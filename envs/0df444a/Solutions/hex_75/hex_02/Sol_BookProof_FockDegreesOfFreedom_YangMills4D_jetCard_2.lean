-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.YangMills4D.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:41.817414+00:00
-- url     : https://prove2.me/submissions/8e80e628-f5ea-4305-8bb4-5d005dd782f4

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.YangMills4D.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.YangMills4D



open Fintype
theorem solution : Fintype.card Jet = 164 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
