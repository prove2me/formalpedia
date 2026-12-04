-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.crtProcedure_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T16:50:57.236352+00:00
-- url     : https://prove2.me/submissions/297862ee-02b3-433a-b073-9c7e50637a7f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_fe.hex_05.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtTransport_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.crt true)) := by
  exact crtTransport_inverse_degree_one
