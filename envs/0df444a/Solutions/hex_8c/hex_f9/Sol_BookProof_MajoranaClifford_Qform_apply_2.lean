-- Prove2me | solution 2 for BookProof.MajoranaClifford.Qform_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:43:56.125673+00:00
-- url     : https://prove2.me/submissions/49a85b75-740e-436c-866b-88e8edff9d5c

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.Qform_apply
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (v : V) : Qform v = ⟪v, v⟫ := by 
  rfl
