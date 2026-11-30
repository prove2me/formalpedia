-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.d_pow_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:53.81029+00:00
-- url     : https://prove2.me/submissions/97efc6b4-0af8-47c1-ad6b-9ff790307a70

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob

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
variable {R : Type} [CommRing R] {d m n : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (p : ℕ) [CharP R p] (v : Fin n × Fin d) (f : PS R n d) : pderiv R v (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  have hp : (p : R) = 0 := CharP.cast_eq_zero R p
  have h0 : (p : MvPowerSeries (Fin n × Fin d) R) = 0 := by
    rw [← map_natCast (algebraMap R (MvPowerSeries (Fin n × Fin d) R)), hp, map_zero]
  rw [nsmul_eq_mul, h0, zero_mul]
end PositivityTheory.HtPt.Cb
