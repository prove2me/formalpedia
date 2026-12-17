-- Prove2me | solution 1 for GlobalTheory.T.epi_of_finite_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:44:17.756812+00:00
-- url     : https://prove2.me/submissions/4e1dd4db-ebc2-4b8f-ac90-76c2a8451ee8

import Mathlib
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpiOfFiniteFlat
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_9b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpiOfFiniteFlatStatement
import Theorems.hex_2f.hex_8c.Thm_GlobalTheory_CompanionTheory_Dblock_epiOfFF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Tls2.Zar3.Ch1.EpiOfFF := by
  first | exact @GlobalTheory.CompanionTheory.Dblock.epiOfFF | exact GlobalTheory.CompanionTheory.Dblock.epiOfFF | (intros; apply GlobalTheory.CompanionTheory.Dblock.epiOfFF <;> assumption)
end _root_.GlobalTheory.T
