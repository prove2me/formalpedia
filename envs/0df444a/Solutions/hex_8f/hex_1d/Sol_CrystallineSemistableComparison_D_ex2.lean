-- Prove2me | solution 1 for CrystallineSemistableComparison.D.ex2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:28.588351+00:00
-- url     : https://prove2.me/submissions/3f077311-b644-4806-b7e8-34f9adda1bcd

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_7e.hex_fc.Thm_CrystallineSemistableComparison_D_grF_apply
import Theorems.hex_4c.hex_fd.Thm_CrystallineSemistableComparison_D_fv_incF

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
theorem _root_.solution (h : RGr l) (A : PAlg l) (n r : ℕ) (w : (FilF l n (r + 1)).obj A) : grF h A n r (incF A n r w) = 0 := by
  rw [grF_apply h A _ 0 (by rw [fv_incF, map_zero, zero_mul, sub_zero]; exact fv_mem w), map_zero, map_zero]
end CrystallineSemistableComparison.D
