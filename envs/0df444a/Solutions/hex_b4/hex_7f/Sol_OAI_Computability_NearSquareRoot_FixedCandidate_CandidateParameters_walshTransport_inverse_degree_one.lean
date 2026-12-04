-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.walshTransport_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T17:08:59.090544+00:00
-- url     : https://prove2.me/submissions/f218c177-3e6e-4cc6-a8cd-1dcbaf5c1f0a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_dc.hex_00.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshProfile_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.walsh true)) := by
  exact walshProfile_inverse_degree_one
