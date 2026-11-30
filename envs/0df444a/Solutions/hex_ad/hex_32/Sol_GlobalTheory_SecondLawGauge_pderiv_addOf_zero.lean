-- Prove2me | solution 1 for GlobalTheory.SecondLawGauge.pderiv_addOf_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:17.084156+00:00
-- url     : https://prove2.me/submissions/88e018d6-4694-490e-8a41-40cb3a81f12e

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvGermEvThreePoints
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_SecondLawGauge_pderiv_ev
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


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
open GlobalTheory GlobalTheory.SecondLawGauge
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.SecondLawGauge
theorem _root_.solution {n : ℕ} (F : Fin d → PS k 2 d) (a b : Pt k n d) (ha : GP a) (hb : GP b)
    (v : Fin n × Fin d) (h1 : ∀ l, pderiv k v (a l) = 0) (h2 : ∀ l, pderiv k v (b l) = 0) (l : Fin d) :
    pderiv k v (addOf F a b l) = 0 := by
  unfold addOf
  rw [pderiv_ev _ (pair_points_zero_constant ha hb), Fin.sum_univ_two]
  simp [h1, h2]
end GlobalTheory.SecondLawGauge
