-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_ad_sy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:29:02.995159+00:00
-- url     : https://prove2.me/submissions/84aec1bc-82a5-4a59-8f45-1f67ef867b7c

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_64.hex_9b.Thm_PositivityTheory_HtPt_Ca_axOne_compL
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_HtPt_Ca_bil_compL
import Theorems.hex_93.hex_38.Thm_PositivityTheory_HtPt_Ca_bil_compR
import Theorems.hex_a0.hex_4d.Thm_PositivityTheory_HtPt_Ca_ax_ad
import Theorems.hex_dd.hex_35.Thm_PositivityTheory_HtPt_Ca_ax_sy
import Theorems.hex_61.hex_10.Thm_PositivityTheory_HtPt_Ca_axOne_mul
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
theorem _root_.solution (B : FB R d O) (a : O) : bil (B.ad a) 1 1 + (bil (B.ad (star a)) 1 1).transpose +
    (rho B a).transpose * bil B.sy 1 1 = bil B.sy 1 1 * rho B (star a) := by
  have ha : Z (B.A.act a) := B.A.const a
  have hs : Z (B.A.act (star a)) := B.A.const (star a)
  have e := congrArg (fun g => bil g 1 1) (B.ad_sy a)
  rw [bil_mul_left (axOne_mul (ax_ad B a) (axOne_swap (ax_ad B _))) (axOne_compL (ax_sy B) ha),
    bil_mul_left (ax_ad B a) (axOne_swap (ax_ad B _)), bil_swap,
    bil_compL (ax_sy B) ha, bil_compR (ax_sy B) hs] at e
  exact e
end PositivityTheory.HtPt.Ca
