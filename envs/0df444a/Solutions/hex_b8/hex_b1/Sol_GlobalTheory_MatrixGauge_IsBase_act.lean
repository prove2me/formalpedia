-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.IsBase.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:47:52.682409+00:00
-- url     : https://prove2.me/submissions/2facb954-2463-4d0f-bc00-7de578a407c6

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_QuadDeriv_baseChange_comp1
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1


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
namespace IsBase
theorem _root_.solution (a : O) {P : Pt k m d} (hP : IsBase R P) : IsBase R (comp1 (B.actK k a) P) := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  exact ⟨comp1 (B.A.act a) Q, gp_comp1 _ _ (B.A.const a) hQ, (baseChange_comp1 _ _ _ hQ).symm⟩
end IsBase
end GlobalTheory.MatrixGauge
