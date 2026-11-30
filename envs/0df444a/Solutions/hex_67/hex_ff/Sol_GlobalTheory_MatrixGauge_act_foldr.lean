-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.act_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:55.073425+00:00
-- url     : https://prove2.me/submissions/1b1bebe6-b3c1-480e-8222-485f79434da6

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_0f.hex_0b.Thm_GlobalTheory_MatrixGauge_gp_act
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_MatrixGauge_isBase_foldr
import Theorems.hex_61.hex_1c.Thm_GlobalTheory_MatrixGauge_act_add
import Theorems.hex_a2.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_zero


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
theorem _root_.solution (a : O) {ι : Type} {g : ι → Pt k m d} (hg : ∀ b, IsBase R (g b)) (L : List ι) :
    comp1 (B.actK k a) (L.foldr (fun b acc => addOf (B.FK k) (g b) acc) 0) =
      L.foldr (fun b acc => addOf (B.FK k) (comp1 (B.actK k a) (g b)) acc) 0 := by
  induction L with
  | nil => exact gt_comp1_zero _ (gp_act B a)
  | cons b L ih => rw [List.foldr_cons, List.foldr_cons, act_add B a (hg b) (isBase_foldr B hg L), ih]
end GlobalTheory.MatrixGauge
