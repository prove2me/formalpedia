-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.bk_fr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:05:09.590742+00:00
-- url     : https://prove2.me/submissions/203909fd-3570-46c2-a32d-47ccfc92486e

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Theorems.hex_c3.hex_8c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_bk_fr_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) (i i' : ℕ) (h : i ≤ i') (h' : i' < r) :
    F.fr j i ≤ F.fr j i' := by
  rcases Nat.lt_or_eq_of_le h with h1 | h1
  · exact le_of_lt (bk_fr_lt hV j i i' h1 h')
  · rw [h1]
end Formalism.MainNotions.SelectionLemmas.Pf
