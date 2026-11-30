-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.small_foldr_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:18.682466+00:00
-- url     : https://prove2.me/submissions/12f67199-fc90-4104-bb97-75f6effe3fc1

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_74.hex_28.Thm_GlobalTheory_MatrixGauge_Small_congr
import Theorems.hex_53.hex_85.Thm_GlobalTheory_MatrixGauge_Small_neg
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_MatrixGauge_IsBase_gp
import Theorems.hex_2f.hex_51.Thm_GlobalTheory_MatrixGauge_IsBase_add
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_MatrixGauge_isBase_foldr
import Theorems.hex_c7.hex_b6.Thm_GlobalTheory_MatrixGauge_gauge_zero_right
import Theorems.hex_e6.hex_5b.Thm_GlobalTheory_MatrixGauge_small_add_right
import Theorems.hex_48.hex_88.Thm_GlobalTheory_FramePull_ExpIntegral_add
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_FramePull_ExpIntegral_neg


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
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {B : FB R d O} {h : PS k 2 d} {m : ℕ}
namespace GlobalTheory.MatrixGauge
theorem _root_.solution (hh : B.IsCanonGauge k h) {ι : Type} {g : ι → Pt k m d} (hg : ∀ b, IsBase R (g b))
    {P : Pt k m d} (hP : IsBase R P) (L : List ι) :
    Small R (ev ![P, L.foldr (fun b acc => addOf (B.FK k) (g b) acc) 0] h -
      (L.map fun b => ev ![P, g b] h).sum) := by
  induction L with
  | nil => exact small_zero.congr (by rw [List.foldr_nil, gauge_zero_right hh hP.gp]; simp)
  | cons b L ih =>
    refine (ih.add (small_add_right hh hP (hg b) (isBase_foldr B hg L)).neg).congr ?_
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    ring
end GlobalTheory.MatrixGauge
