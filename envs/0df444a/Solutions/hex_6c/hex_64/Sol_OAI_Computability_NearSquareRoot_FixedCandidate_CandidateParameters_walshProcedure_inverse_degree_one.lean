-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.walshProcedure_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T16:51:04.295595+00:00
-- url     : https://prove2.me/submissions/d4388047-b7b0-4955-a27e-67dae87094c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_b4.hex_7f.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshTransport_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.walsh true)) := by
  exact walshTransport_inverse_degree_one
