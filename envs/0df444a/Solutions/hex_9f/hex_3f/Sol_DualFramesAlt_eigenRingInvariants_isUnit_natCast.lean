-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:52.925126+00:00
-- url     : https://prove2.me/submissions/4ed5cb9e-1098-40a5-93b8-310c0bd739a3

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_47.hex_5a.Thm_DualFramesAlt_eigenRingInvariants_isUnit_of_toZMod_ne_zero
import Theorems.hex_99.hex_45.Thm_DualFramesAlt_eigenRingInvariants_natCast_ne_zero_zmod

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
theorem _root_.solution {n : ℕ} (h0 : 0 < n) (hn : n < l) : IsUnit (n : ℤ_[l]) := by
  apply isUnit_of_toZMod_ne_zero
  rw [map_natCast]
  exact natCast_ne_zero_zmod h0 hn
end DualFramesAlt.eigenRingInvariants
