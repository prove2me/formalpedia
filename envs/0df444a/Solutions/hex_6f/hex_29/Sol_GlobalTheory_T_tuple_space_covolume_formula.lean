-- Prove2me | solution 1 for GlobalTheory.T.tuple_space_covolume_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:35:24.391627+00:00
-- url     : https://prove2.me/submissions/2346f5dc-287f-4de9-a1bb-e4d94834b9c3

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleSpaceCovolumeFormula
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_f7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleSpaceCovolumeFormulaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d1.hex_f6.Thm_GlobalTheory_CompanionTheory_SiegelND_TupCovolume_tupCovol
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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.KWhit.MeasP.TupCovol := by
  first | exact @GlobalTheory.CompanionTheory.SiegelND.TupCovolume.tupCovol | exact GlobalTheory.CompanionTheory.SiegelND.TupCovolume.tupCovol | (intros; apply GlobalTheory.CompanionTheory.SiegelND.TupCovolume.tupCovol <;> assumption)
end _root_.GlobalTheory.T
