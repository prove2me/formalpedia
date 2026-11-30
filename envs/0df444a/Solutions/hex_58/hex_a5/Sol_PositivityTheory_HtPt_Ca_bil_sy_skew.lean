-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_sy_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:47:24.40713+00:00
-- url     : https://prove2.me/submissions/3c8acfd0-0c71-432d-b53b-c64b835e2760

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_dd.hex_35.Thm_PositivityTheory_HtPt_Ca_ax_sy
import Theorems.hex_82.hex_d3.Thm_PositivityTheory_HtPt_Ca_axOne_swap
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left
import Theorems.hex_d4.hex_d2.Thm_PositivityTheory_HtPt_Ca_bil_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (B : FB R d O) : (bil B.sy 1 1).transpose = - bil B.sy 1 1 := by
  have e := congrArg (fun g => bil g 1 1) B.sy_inv
  rw [bil_mul_left (ax_sy B) (axOne_swap (ax_sy B)), bil_swap] at e
  have h0 : bil (1 : PS R 2 d) 1 1 = 0 := by
    ext i j
    simp [bil, coeff_one]
  rw [h0] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
end PositivityTheory.HtPt.Ca
