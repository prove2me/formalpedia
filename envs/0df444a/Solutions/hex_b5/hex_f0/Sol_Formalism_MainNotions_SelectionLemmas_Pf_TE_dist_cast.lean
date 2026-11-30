-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.dist_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:04.094057+00:00
-- url     : https://prove2.me/submissions/44787228-3cb8-46b1-b4b1-4479323fd5d9

import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution {F : Frames n' r} {j x : ℤ} (hx : x ∈ F.letters j) : (F.dist j x : ℤ) = F.fr j (r - 1) - x := by
  have hx' := (Finset.mem_filter.mp hx).1
  rw [Finset.mem_Icc] at hx'
  show (((F.fr j (r - 1) - x).toNat : ℕ) : ℤ) = F.fr j (r - 1) - x
  exact Int.toNat_of_nonneg (by omega)
end Formalism.MainNotions.SelectionLemmas.Pf.TE
