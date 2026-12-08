-- Prove2me | solution 2 for BookProof.ChapterCoherentOccupation.coherentOccupation_eq_poissonPMFReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:40.197503+00:00
-- url     : https://prove2.me/submissions/2c30efd0-7528-4da9-9e58-08b8fe421bc2

-- Generated from ChapterCoherentOccupation.lean — theorem BookProof.ChapterCoherentOccupation.coherentOccupation_eq_poissonPMFReal
import Mathlib
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
open BookProof.ChapterCoherentOccupation


noncomputable section


open Real Nat ProbabilityTheory
theorem solution (r : NNReal) (n : ℕ) :
    coherentOccupation r n = poissonPMFReal r n := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
