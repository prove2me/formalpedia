-- Prove2me | solution 1 for CrystallineSemistableComparison.D.ex3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:24.112147+00:00
-- url     : https://prove2.me/submissions/dd391550-0da3-427c-8a55-548e13dc678e

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_50.hex_93.Thm_CrystallineSemistableComparison_D_grx_spec
import Theorems.hex_43.hex_a7.Thm_CrystallineSemistableComparison_D_ex1
import Theorems.hex_8f.hex_1d.Thm_CrystallineSemistableComparison_D_ex2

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
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RGr l) (A : PAlg l) (n r : ℕ) (y : (FilF l n r).obj A) : grF h A n r y = 0 ↔ y ∈ Set.range (incF A n r) := by
  constructor
  · exact ex1 h A n r y _ (grx_spec h y)
  · rintro ⟨w, rfl⟩
    exact ex2 h A n r w
end CrystallineSemistableComparison.D
