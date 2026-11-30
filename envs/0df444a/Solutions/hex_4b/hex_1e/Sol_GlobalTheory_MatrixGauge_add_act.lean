-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.add_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:05.627886+00:00
-- url     : https://prove2.me/submissions/9b37be2d-47db-4f8e-bac0-eced91613f8a

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_0f.hex_0b.Thm_GlobalTheory_MatrixGauge_gp_act
import Theorems.hex_95.hex_60.Thm_GlobalTheory_FramePull_actK_add
import Theorems.hex_98.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_addOf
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.MatrixGauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra R k] (B : FB R d O) {m : ℕ}
namespace GlobalTheory.MatrixGauge
theorem _root_.solution (a c : O) {P : Pt k m d} (hP : GP P) :
    comp1 (B.actK k (a + c)) P = addOf (B.FK k) (comp1 (B.actK k a) P) (comp1 (B.actK k c) P) := by
  rw [FramePull.actK_add]
  exact evP_addOf ![P] (single_point_zero_constant hP) _ _ _ (gp_act B a) (gp_act B c)
end GlobalTheory.MatrixGauge
