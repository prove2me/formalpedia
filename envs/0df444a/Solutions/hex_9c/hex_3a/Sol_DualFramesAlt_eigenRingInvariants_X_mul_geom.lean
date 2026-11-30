-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.X_mul_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:09.530535+00:00
-- url     : https://prove2.me/submissions/ec4a554b-e007-402a-ac46-db862329eaa1

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_41.hex_ca.Thm_DualFramesAlt_eigenRingInvariants_brk_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution : (X : PowerSeries ℤ_[l]) * ∑ j ∈ Finset.range l, (1 + X) ^ j = brk l (l : ℤ_[l]) := by
  rw [brk_l, ← geom_sum_mul, add_sub_cancel_left, mul_comm]
end DualFramesAlt.eigenRingInvariants
