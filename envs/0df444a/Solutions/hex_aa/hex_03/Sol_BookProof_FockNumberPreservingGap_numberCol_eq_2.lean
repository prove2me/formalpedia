-- Prove2me | solution 2 for BookProof.FockNumberPreservingGap.numberCol_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:04.784883+00:00
-- url     : https://prove2.me/submissions/9677c97c-e718-404e-81a4-d49c3fbe566d

-- Generated from ChapterFockNumberPreservingGap.lean — theorem BookProof.FockNumberPreservingGap.numberCol_eq
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
open BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FarisLavine BookProof.NavierStokesFlow
theorem solution (k : ℕ) : numberCol k = Finsupp.single k (1 : ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
