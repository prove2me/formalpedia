-- Prove2me | solution 2 for BookProof.ChapterUnitaryTransport.adjointDomain_mulOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:55.163467+00:00
-- url     : https://prove2.me/submissions/83402903-7df8-45d3-ae3b-9606519d6542

-- Generated from ChapterUnitaryTransport.lean — theorem BookProof.ChapterUnitaryTransport.adjointDomain_mulOp
import Mathlib
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterF7
open BookProof.ChapterUnboundedPosition
open BookProof.ChapterUnitaryTransport


open scoped InnerProductSpace


variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem solution (f : ℤ → ℝ) :
    adjointDomain (mulDomain f) (mulOp f) = BookProof.ChapterUnboundedPosition.adjointDomain f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
