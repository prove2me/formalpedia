-- Prove2me | solution 2 for GlobalTheory.T.affine_forms_of_form_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T17:47:13.944506+00:00
-- url     : https://prove2.me/submissions/dd31272b-adab-46ef-b32f-dc6318300ffb

import Mathlib
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniquenessStatement
import Theorems.hex_5e.hex_fd.Thm_GlobalTheory_CompanionTheory_AffOmP_affOm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CrystallineSemistableComparison.Onto.FormUniq → CrystallineSemistableComparison.Onto.AffOm := by
  first | exact @GlobalTheory.CompanionTheory.AffOmP.affOm | exact GlobalTheory.CompanionTheory.AffOmP.affOm | (intros; apply GlobalTheory.CompanionTheory.AffOmP.affOm <;> assumption)
end _root_.GlobalTheory.T
