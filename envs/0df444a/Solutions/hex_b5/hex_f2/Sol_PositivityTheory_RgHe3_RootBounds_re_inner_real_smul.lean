-- Prove2me | solution 1 for PositivityTheory.RgHe3.RootBounds.re_inner_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:39.924911+00:00
-- url     : https://prove2.me/submissions/5c9caf34-6699-4ecc-a86a-ca3e7da0d94a

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_6b.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootInnerBounds_RootBoundOfSquareIdentity
import Theorems.hex_a6.hex_f5.Thm_P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734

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
theorem _root_.solution (r : ℝ) (v : M) : (⟪(r : ℂ) • v, v⟫_ℂ).re = r * ‖v‖ ^ 2 := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← norm_sq_eq_re']
end PositivityTheory.RgHe3.RootBounds
