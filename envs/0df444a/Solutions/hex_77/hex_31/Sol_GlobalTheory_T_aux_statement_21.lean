-- Prove2me | solution 1 for GlobalTheory.T.aux_statement_21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:54:02.259788+00:00
-- url     : https://prove2.me/submissions/e3877a83-3c64-413d-822c-0ea5b23065c1

import Mathlib
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_de.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatementStatement
import Theorems.hex_49.hex_23.Thm_GlobalTheory_CompanionTheory_RegroupFin_regroup
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.Regroup := by
  first | exact @GlobalTheory.CompanionTheory.RegroupFin.regroup | exact GlobalTheory.CompanionTheory.RegroupFin.regroup | (intros; apply GlobalTheory.CompanionTheory.RegroupFin.regroup <;> assumption)
end _root_.GlobalTheory.T
