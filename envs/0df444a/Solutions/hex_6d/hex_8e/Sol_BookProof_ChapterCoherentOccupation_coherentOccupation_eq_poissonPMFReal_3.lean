-- Prove2me | solution 3 for BookProof.ChapterCoherentOccupation.coherentOccupation_eq_poissonPMFReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:14.836487+00:00
-- url     : https://prove2.me/submissions/f0436e09-e591-4853-baf4-c902776325e0

-- Generated from ChapterCoherentOccupation.lean — theorem BookProof.ChapterCoherentOccupation.coherentOccupation_eq_poissonPMFReal
import Mathlib
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
open BookProof.ChapterCoherentOccupation


noncomputable section


open Real Nat ProbabilityTheory
theorem solution (r : NNReal) (n : ℕ) :
    coherentOccupation r n = poissonPMFReal r n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coherentOccupation; try unfold poissonPMFReal; first | rfl | omega | ring | norm_num | simp_all | grind)
