-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.YangMills3D.ghostRawCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:13.29986+00:00
-- url     : https://prove2.me/submissions/c19ef38c-ac10-419b-9c68-c06fb40dc195

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.YangMills3D.ghostRawCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.YangMills3D



open Fintype
theorem solution : Fintype.card GhostRaw = 31 + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
