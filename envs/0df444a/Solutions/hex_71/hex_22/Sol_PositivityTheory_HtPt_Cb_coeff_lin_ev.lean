-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.coeff_lin_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:40:28.17758+00:00
-- url     : https://prove2.me/submissions/ea747d3b-0481-4169-bb60-b670758bb010

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_HtPt_Cb_ccev
import Theorems.hex_fe.hex_11.Thm_PositivityTheory_HtPt_Cb_d1
import Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv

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
theorem _root_.solution {φ : Pt R 1 d} (hφ : Z φ) (f : PS R 1 d) (j : Fin d) :
    coeff (Finsupp.single ((0 : Fin 1), j) 1) (ev ![φ] f) =
      ∑ c, coeff (Finsupp.single ((0 : Fin 1), c) 1) f * lin φ 1 c j := by
  rw [← cc_pderiv, d1 hφ, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, ccev (by (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)), cc_pderiv, cc_pderiv, lin]
end PositivityTheory.HtPt.Cb
