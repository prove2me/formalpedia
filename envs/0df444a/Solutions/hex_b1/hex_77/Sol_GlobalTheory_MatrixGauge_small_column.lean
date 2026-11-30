-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.small_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:36.496813+00:00
-- url     : https://prove2.me/submissions/47f901e8-8b84-4b75-8581-818f93006a91

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_74.hex_28.Thm_GlobalTheory_MatrixGauge_Small_congr
import Theorems.hex_30.hex_a6.Thm_GlobalTheory_MatrixGauge_Small_sum_sub
import Theorems.hex_2f.hex_79.Thm_GlobalTheory_MatrixGauge_Small_trans
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_MatrixGauge_IsBase_gp
import Theorems.hex_17.hex_f7.Thm_GlobalTheory_MatrixGauge_isBase_pt
import Theorems.hex_0f.hex_0b.Thm_GlobalTheory_MatrixGauge_gp_act
import Theorems.hex_b8.hex_b1.Thm_GlobalTheory_MatrixGauge_IsBase_act
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_MatrixGauge_isBase_foldr
import Theorems.hex_4b.hex_9f.Thm_GlobalTheory_MatrixGauge_act_act
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_MatrixGauge_act_foldr
import Theorems.hex_09.hex_31.Thm_GlobalTheory_MatrixGauge_small_balanced
import Theorems.hex_7b.hex_8c.Thm_GlobalTheory_MatrixGauge_small_foldr_left
import Theorems.hex_85.hex_d6.Thm_GlobalTheory_MatrixGauge_small_foldr_right
import Theorems.hex_f6.hex_14.Thm_GlobalTheory_QuadDeriv_formalSubst_single_of_formalSubst_two
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_f8.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right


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
theorem _root_.solution (hh : B.IsCanonGauge k h) (w0 : O) (y : Fin m → O) :
    Small R (ev (n := m) ![(List.finRange m).foldr
        (fun b acc => addOf (B.FK k) (comp1 (B.actK k (y b)) (pt k d b)) acc) 0] (B.hL k h w0) -
      ∑ b : Fin m, ∑ b' : Fin m,
        ev (n := m) ![pt k d b, comp1 (B.actK k (w0 * (star (y b) * y b'))) (pt k d b')] h) := by
  have hg : ∀ b, IsBase R (comp1 (B.actK k (y b)) (pt k (n := m) d b)) := fun b => (isBase_pt b).act B _
  have hS := isBase_foldr B hg (List.finRange m)
  rw [FB.hL, gt_comp1_pt_right, formalSubst_single_of_formalSubst_two _ hS.gp _ _ (gp_pt 0) (gp_act B w0), gt_comp1_pt _ hS.gp]
  have h1 := small_foldr_left hh hg (hS.act B w0) (List.finRange m)
  rw [← Fin.sum_univ_def] at h1
  refine h1.trans (Small.sum_sub _ fun b => ?_)
  refine (small_balanced hh (y b) (isBase_pt b) (hS.act B w0)).trans ?_
  rw [act_act B _ _ hS.gp, act_foldr B _ hg]
  have h2 := small_foldr_right hh (fun b' => (hg b').act B (star (y b) * w0)) (isBase_pt b) (List.finRange m)
  rw [← Fin.sum_univ_def] at h2
  refine h2.congr ?_
  congr 1
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [act_act B _ _ (gp_pt b'), show star (y b) * w0 * y b' = w0 * (star (y b) * y b') by ring]
end GlobalTheory.MatrixGauge
