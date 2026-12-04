-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationBuild_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T00:22:25.922864+00:00
-- url     : https://prove2.me/submissions/ca519851-0803-4464-b7cc-bde50047c6ae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_1e.hex_0f.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationTape_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.permutation true)) := by
  exact permutationTape_inverse_degree_one
