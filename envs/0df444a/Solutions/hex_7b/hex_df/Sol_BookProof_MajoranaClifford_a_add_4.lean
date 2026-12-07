-- Prove2me | solution 4 for BookProof.MajoranaClifford.a_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:30:20.172025+00:00
-- url     : https://prove2.me/submissions/88f0f45e-4a94-4e85-9c66-ad12e6e3eaf4

-- Generated from ChapterMajoranaClifford.lean — theorem BookProof.MajoranaClifford.a_add
import Mathlib
import Definitions.hex_96.hex_45.Def_ChapterMajoranaClifford
open BookProof.MajoranaClifford









open RealInnerProductSpace CliffordAlgebra QuadraticMap


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem solution (v w : V) : a (v + w) = a v + a w := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
