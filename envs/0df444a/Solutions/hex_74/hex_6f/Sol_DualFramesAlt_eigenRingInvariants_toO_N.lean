-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.toO_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:11.561422+00:00
-- url     : https://prove2.me/submissions/2baed7ff-ffd5-48a2-8ba2-1bb1c59f5d91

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
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution : toO (brk l (l : ℤ_[l])) = (1 + X) ^ l - 1 := by
  rw [brk_l]
  simp
end DualFramesAlt.eigenRingInvariants
