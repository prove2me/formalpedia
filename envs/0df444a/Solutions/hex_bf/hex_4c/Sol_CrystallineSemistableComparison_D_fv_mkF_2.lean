-- Prove2me | solution 2 for CrystallineSemistableComparison.D.fv_mkF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:07:45.383426+00:00
-- url     : https://prove2.me/submissions/2e68f282-7fbc-4c8b-8721-f39bbd6cecd5

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
theorem solution {A : PAlg l} {n r : ℕ} (z : A.Acr n) (hz : z ∈ A.Fil n r) : fv (mkF (l := l) z hz) = z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
