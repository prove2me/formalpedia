-- Prove2me | solution 1 for CrystallineSemistableComparison.D.rt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:42.809356+00:00
-- url     : https://prove2.me/submissions/73f171e8-a12a-4233-a095-3018a15c99b0

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_41.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PowersGood
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesTens
import Theorems.hex_65.hex_7d.Thm_CrystallineSemistableComparison_D_isRt_rt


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
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (k N : ℕ) : rt l (k + N) ^ (l ^ N) = rt l k := by
  induction N with
  | zero => rw [pow_zero, pow_one, add_zero]
  | succ N ih => rw [pow_succ', pow_mul, ← add_assoc, (isRt_rt l).1 (k + N), ih]
end CrystallineSemistableComparison.D
