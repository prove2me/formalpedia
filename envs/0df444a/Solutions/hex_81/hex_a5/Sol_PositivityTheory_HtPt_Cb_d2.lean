-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:57:01.645877+00:00
-- url     : https://prove2.me/submissions/2f91939a-7f23-4ccd-be04-edd6c7be3aa4

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev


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
theorem _root_.solution {x y : Pt R n d} (hx : Z x) (hy : Z y) (f : PS R 2 d) (v : Fin n × Fin d) :
    pderiv R v (ev ![x, y] f) = ∑ c, ev ![x, y] (pderiv R ((0 : Fin 2), c) f) * pderiv R v (x c) +
      ∑ c, ev ![x, y] (pderiv R ((1 : Fin 2), c) f) * pderiv R v (y c) := by
  rw [LogPf.pderiv_ev (show ZZ ![x, y] by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)), Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
end PositivityTheory.HtPt.Cb
