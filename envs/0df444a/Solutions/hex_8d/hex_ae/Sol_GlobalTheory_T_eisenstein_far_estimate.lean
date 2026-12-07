-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_far_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:30.822223+00:00
-- url     : https://prove2.me/submissions/eadd277c-ebf3-41ef-ae3d-c3c7339d59d3

import Mathlib
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimate
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_ea.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimateStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_31.hex_c5.Thm_GlobalTheory_CompanionTheory_FarSeries_eFar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.SwEis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EFar := by
  first | exact @GlobalTheory.CompanionTheory.FarSeries.eFar | exact GlobalTheory.CompanionTheory.FarSeries.eFar | (intros; apply GlobalTheory.CompanionTheory.FarSeries.eFar <;> assumption)
end _root_.GlobalTheory.T
