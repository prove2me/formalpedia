-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.ev_d_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:36:15.106638+00:00
-- url     : https://prove2.me/submissions/cae37581-ec12-4d6e-a627-b027207a743b

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_77.hex_1d.Thm_PositivityTheory_HtPt_Cb_dmul
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {b : Fin m → Pt R n d} (hb : ZZ b) (v : Fin m × Fin d) (f : ℕ → PS R m d)
    (h : ∀ k, ev b (pderiv R v (f k)) = 0) (N : ℕ) : ev b (pderiv R v (∏ k ∈ Finset.range N, f k)) = 0 := by
  induction N with
  | zero => simp [evz hb]
  | succ N ih =>
    rw [Finset.prod_range_succ, dmul, eva hb, evm hb, evm hb, ih, h, zero_mul, mul_zero, add_zero]
end PositivityTheory.HtPt.Cb
