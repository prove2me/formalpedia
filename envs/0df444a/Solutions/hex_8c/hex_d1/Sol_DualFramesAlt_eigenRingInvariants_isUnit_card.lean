-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.isUnit_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:25.375775+00:00
-- url     : https://prove2.me/submissions/c711f3c1-a7e2-4b0d-b932-4c2408cfbaf6

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_9f.hex_3f.Thm_DualFramesAlt_eigenRingInvariants_isUnit_natCast
import Theorems.hex_53.hex_67.Thm_DualFramesAlt_eigenRingInvariants_card_roots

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
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsDomain O]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s e : ℕ} [NeZero s] (hes : e * s = l - 1) :
    IsUnit ((Fintype.card (rootsOfUnity s ℤ_[l]) : ℕ) : O) := by
  have hl2 := hl.out.two_le
  have hs0 : s ≠ 0 := NeZero.ne s
  have he0 : e ≠ 0 := by
    rintro rfl
    omega
  have hse : s ≤ e * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero he0)
  have hsl : s < l := by
    generalize e * s = q at hes hse
    omega
  rw [card_roots hes]
  have hu := (isUnit_natCast (l := l) (Nat.pos_of_ne_zero hs0) hsl).map (algebraMap ℤ_[l] O)
  rwa [map_natCast] at hu
end DualFramesAlt.eigenRingInvariants
