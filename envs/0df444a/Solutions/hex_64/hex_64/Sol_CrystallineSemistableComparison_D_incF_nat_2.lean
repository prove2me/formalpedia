-- Prove2me | solution 2 for CrystallineSemistableComparison.D.incF_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:30:49.991782+00:00
-- url     : https://prove2.me/submissions/13b3111b-1160-4368-a484-1ee4f291965b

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
theorem solution {A B : PAlg l} (f : A ⟶ B) (n r : ℕ) (z : (FilF l n (r + 1)).obj A) :
    incF B n r (((FilF l n (r + 1)).map f).hom z) = ((FilF l n r).map f).hom (incF A n r z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
