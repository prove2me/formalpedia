-- Prove2me | solution 1 for GlobalTheory.T.finite_of_finite_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:28.018488+00:00
-- url     : https://prove2.me/submissions/3c5cabed-4075-4840-81b1-4287fac0918a

import Mathlib
import Definitions.hex_38.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfFiniteFibres
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfFiniteFibresStatement
import Theorems.hex_14.hex_e2.Thm_GlobalTheory_CompanionTheory_AbFibre_finiteOfFibres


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
theorem _root_.solution : PositivityTheory.Tls2.Zar3.Ch1.FiniteOfFibres := by
  first | exact @GlobalTheory.CompanionTheory.AbFibre.finiteOfFibres | exact GlobalTheory.CompanionTheory.AbFibre.finiteOfFibres | (intros; apply GlobalTheory.CompanionTheory.AbFibre.finiteOfFibres <;> assumption)
end _root_.GlobalTheory.T
