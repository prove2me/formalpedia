-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.walshProcedure_forward_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T16:51:02.665007+00:00
-- url     : https://prove2.me/submissions/0a17cf0a-af8e-4360-8a69-714217ce18b3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_31.hex_e4.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshTransport_forward_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.walsh false)) := by
  exact walshTransport_forward_degree_one
