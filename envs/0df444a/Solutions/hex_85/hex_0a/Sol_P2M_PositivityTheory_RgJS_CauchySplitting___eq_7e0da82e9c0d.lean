-- Prove2me | solution 1 for P2M_PositivityTheory_RgJS_CauchySplitting___eq_7e0da82e9c0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:59.383566+00:00
-- url     : https://prove2.me/submissions/3dc5782d-8c61-45d5-9918-ac29c4dac4a1

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting
variable {ι L : Type} [Zero L]
namespace PositivityTheory.RgJS.CauchySplitting
theorem _root_.solution (F : ι → L → ℂ) (h0 : ∀ w, F w 0 = 1) (l : ι →₀ L) (T : Finset ι) (hT : l.support ⊆ T) :
    Φ F l = ∏ w ∈ T, F w (l w) := by
  unfold Φ
  refine Finset.prod_subset hT fun w _ hw => ?_
  rw [Finsupp.notMem_support_iff.1 hw, h0]
end PositivityTheory.RgJS.CauchySplitting
