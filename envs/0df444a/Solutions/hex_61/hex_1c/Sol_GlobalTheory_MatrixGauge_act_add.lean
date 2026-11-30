-- Prove2me | solution 1 for GlobalTheory.MatrixGauge.act_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:00.609837+00:00
-- url     : https://prove2.me/submissions/2e65a43a-2907-4d68-a536-be91f033f219

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
import Theorems.hex_b8.hex_b1.Thm_GlobalTheory_MatrixGauge_IsBase_act
import Theorems.hex_fa.hex_02.Thm_GlobalTheory_QuadDeriv_baseChange_addOf
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_QuadDeriv_baseChange_comp1
import Theorems.hex_98.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_addOf
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.MatrixGauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra R k] (B : FB R d O) {m : ℕ}
namespace GlobalTheory.MatrixGauge
theorem _root_.solution (a : O) {P Q : Pt k m d} (hP : IsBase R P) (hQ : IsBase R Q) :
    comp1 (B.actK k a) (addOf (B.FK k) P Q) =
      addOf (B.FK k) (comp1 (B.actK k a) P) (comp1 (B.actK k a) Q) := by
  obtain ⟨P, hP, rfl⟩ := hP
  obtain ⟨Q, hQ, rfl⟩ := hQ
  have hV := pair_points_zero_constant hP hQ
  have p0 : GP (pt R (n := 2) d 0) := gp_pt 0
  have p1 : GP (pt R (n := 2) d 1) := gp_pt 1
  have hc : ∀ {n : ℕ} {X : Pt R n d}, GP X → GP (comp1 (B.A.act a) X) :=
    fun hX => gp_comp1 _ _ (B.A.const a) hX
  have h1 := congrArg (evP ![P, Q]) (B.A.hom a)
  rw [evP_comp1 _ hV _ _ (gp_addOf _ B.G.const _ _ p0 p1), evP_addOf _ hV _ _ _ p0 p1,
    evP_addOf _ hV _ _ _ (hc p0) (hc p1), evP_comp1 _ hV _ _ p0, evP_comp1 _ hV _ _ p1,
    evP_pt _ hV, evP_pt _ hV] at h1
  have h2 : comp1 (B.A.act a) (addOf B.G.F P Q) =
      addOf B.G.F (comp1 (B.A.act a) P) (comp1 (B.A.act a) Q) := h1
  have h3 := congrArg (mapP (algebraMap R k)) h2
  rw [baseChange_comp1 _ _ _ (gp_addOf _ B.G.const _ _ hP hQ), baseChange_addOf _ _ _ _ hP hQ,
    baseChange_addOf _ _ _ _ (hc hP) (hc hQ), baseChange_comp1 _ _ _ hP, baseChange_comp1 _ _ _ hQ] at h3
  exact h3
end GlobalTheory.MatrixGauge
