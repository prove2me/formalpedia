-- Prove2me | solution 2 for BookProof.ChapterA.mem_JY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:19.400123+00:00
-- url     : https://prove2.me/submissions/74343479-e6b7-427e-a186-7c1691eaa158

-- Generated from ChapterA1e.lean — theorem BookProof.ChapterA.mem_JY
import Mathlib
import Definitions.hex_1e.hex_5a.Def_ChapterA1e
import Definitions.hex_79.hex_42.Def_ChapterA
open BookProof.ChapterA


open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace


attribute [local instance] InnerProductSpace.rclikeToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem solution {Y : Submodule ℝ V} {x : V} : x ∈ JY Y ↔ ∃ y ∈ Y, Jmap y = x := by 
  exact Iff.rfl
