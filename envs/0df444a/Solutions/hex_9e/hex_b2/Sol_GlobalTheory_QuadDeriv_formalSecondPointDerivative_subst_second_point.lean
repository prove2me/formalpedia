-- Prove2me | solution 1 for GlobalTheory.QuadDeriv.formalSecondPointDerivative_subst_second_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T20:21:53.11658+00:00
-- url     : https://prove2.me/submissions/9e36baf0-880b-4487-995d-687d58aeb6f2

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_a9.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofDApply
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Theorems.hex_20.hex_dc.Thm_GlobalTheory_QuadDeriv_vec1
import Theorems.hex_b9.hex_2e.Thm_GlobalTheory_QuadDeriv_ev_zero_pts
import Theorems.hex_84.hex_85.Thm_GlobalTheory_QuadDeriv_hX0
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_QuadDeriv_dy_ev
import Theorems.hex_33.hex_60.Thm_GlobalTheory_QuadDeriv_formalSecondPointDerivative_second_coordinate
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.QuadDeriv
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.QuadDeriv
theorem _root_.solution (v : Fin d → k) (f : PS k 1 d) :
    dy v (ev (n := 2) ![pt k d 1] f) = C (lin v f) := by
  rw [dy_ev v _ (single_point_zero_constant (gp_pt 1)), vec1, evP_pt _ hX0, lin, map_sum, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev_zero_pts _ (by intro j; fin_cases j; rfl), map_mul]
  congr 1
  exact formalSecondPointDerivative_second_coordinate v i
end GlobalTheory.QuadDeriv
