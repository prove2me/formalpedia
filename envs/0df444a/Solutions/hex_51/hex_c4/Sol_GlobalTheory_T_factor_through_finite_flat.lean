-- Prove2me | solution 1 for GlobalTheory.T.factor_through_finite_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:39:27.875375+00:00
-- url     : https://prove2.me/submissions/4cee8d03-6c64-4eca-9d31-4faedffc2c29

import Mathlib
import Definitions.hex_e7.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlat
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_95.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlatStatement
import Theorems.hex_24.hex_83.Thm_GlobalTheory_CompanionTheory_FlatFactor_factorThroughFF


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
theorem _root_.solution : PositivityTheory.Tls2.Zar3.Ch1.FactorThroughFF := by
  first | exact @GlobalTheory.CompanionTheory.FlatFactor.factorThroughFF | exact GlobalTheory.CompanionTheory.FlatFactor.factorThroughFF | (intros; apply GlobalTheory.CompanionTheory.FlatFactor.factorThroughFF <;> assumption)
end _root_.GlobalTheory.T
