-- Prove2me | solution 1 for P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:09.921774+00:00
-- url     : https://prove2.me/submissions/23e428ec-8238-4829-a2dd-2f4f43fcd4c3

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_6b.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootInnerBounds_RootBoundOfSquareIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.RootBounds
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.RootBounds
theorem _root_.solution (x : M) : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
  rw [@norm_sq_eq_re_inner ℂ]
  rfl
end PositivityTheory.RgHe3.RootBounds
