-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.s_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:42:04.728242+00:00
-- url     : https://prove2.me/submissions/ae618d11-a63b-451e-b907-b5e73eb29a91

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants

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
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) : 0 < s ∧ s < l := by
  have hl2 := hl.out.two_le
  have hs0 : s ≠ 0 := by
    rintro rfl
    omega
  have he0 : e ≠ 0 := by
    rintro rfl
    omega
  have hse : s ≤ e * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero he0)
  refine ⟨Nat.pos_of_ne_zero hs0, ?_⟩
  generalize e * s = q at hes hse
  omega
end DualFramesAlt.eigenRingInvariants
