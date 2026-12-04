-- Prove2me | solution 1 for GlobalTheory.T.archimedean_family_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:38:16.782411+00:00
-- url     : https://prove2.me/submissions/f2abf5b6-bda5-4e0b-870b-d83a64c51f9b

import Mathlib
import Definitions.hex_ec.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuity
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_b4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuityStatement
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_CompanionTheory_PushFam_integrable_continuousAt_of_linear_push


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
theorem _root_.solution : PositivityTheory.PfSWUS.SchInf.FamCont := by
  first | exact @GlobalTheory.CompanionTheory.PushFam.integrable_continuousAt_of_linear_push | exact GlobalTheory.CompanionTheory.PushFam.integrable_continuousAt_of_linear_push | (intros; apply GlobalTheory.CompanionTheory.PushFam.integrable_continuousAt_of_linear_push <;> assumption)
end _root_.GlobalTheory.T
