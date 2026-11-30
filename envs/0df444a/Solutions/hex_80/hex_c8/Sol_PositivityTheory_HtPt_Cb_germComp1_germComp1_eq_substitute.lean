-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.germComp1_germComp1_eq_substitute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:21.854128+00:00
-- url     : https://prove2.me/submissions/57a8523d-78f4-44a0-91a4-2094a871105f

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (φ : Pt R 1 d) {ψ : Pt R 1 d} {x : Pt R n d} (hψ : Z ψ) (hx : Z x) :
    comp1 (comp1 φ ψ) x = comp1 φ (comp1 ψ x) := ep_comp1 φ (b := ![x]) (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)) hψ
end PositivityTheory.HtPt.Cb
