-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.crtBuild_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T00:22:22.543263+00:00
-- url     : https://prove2.me/submissions/11182fcd-1e08-446f-8bf6-cf29eef3a861
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_d5.hex_0c.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtTape_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.crt true)) := by
  exact crtTape_inverse_degree_one
