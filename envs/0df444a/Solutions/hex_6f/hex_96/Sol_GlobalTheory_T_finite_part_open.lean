-- Prove2me | solution 1 for GlobalTheory.T.finite_part_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:34:08.693305+00:00
-- url     : https://prove2.me/submissions/dea86f6a-8389-40c6-9ca4-60e125396138

import Mathlib
import Definitions.hex_08.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpen
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpenStatement
import Theorems.hex_d1.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_FinOpenGram_finOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.PfSWUS.SchInf.FinOpen := by
  first | exact @GlobalTheory.CompanionTheory.SW.FinOpenGram.finOpen | exact GlobalTheory.CompanionTheory.SW.FinOpenGram.finOpen | (intros; apply GlobalTheory.CompanionTheory.SW.FinOpenGram.finOpen <;> assumption)
end _root_.GlobalTheory.T
