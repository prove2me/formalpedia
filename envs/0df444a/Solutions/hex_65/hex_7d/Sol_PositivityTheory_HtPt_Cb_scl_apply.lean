-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.scl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:10:13.868054+00:00
-- url     : https://prove2.me/submissions/36e26f7e-47e8-40bd-9221-f9cd5b38e6d1

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (w : σ → ℕ) (m : σ →₀ ℕ) (s : σ) : scl w m s = w s * m s := rfl
end PositivityTheory.HtPt.Cb
