-- Prove2me | solution 1 for GlobalTheory.ArcPoint.eventually_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:10:01.498434+00:00
-- url     : https://prove2.me/submissions/27e74443-fd41-4c83-86aa-e969fb6f2567

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_32.hex_82.Thm_GlobalTheory_ArcPoint_add_mem_sumRing
import Theorems.hex_fb.hex_74.Thm_GlobalTheory_ArcPoint_mul_mem_sumRing
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_ArcPoint_neg_mem_sumRing
import Theorems.hex_05.hex_1e.Thm_GlobalTheory_ArcPoint_mem_sumRing_coe
import Theorems.hex_b2.hex_e1.Thm_GlobalTheory_ArcPoint_eventually_of_affine
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_Points_valR_neg
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution {Y Z : Scheme.{0}} {O F : Type} [CommRing O] [CommRing F]
    {β : O →+* F} {g : Z ⟶ Y} {s : Y ⟶ Sp O} {t : Z ⟶ Sp F} (H : IsPullback g t s (spMap β))
    (y : Sp ℂ⸨X⸩ ⟶ Z) (z : ℂ → (Sp ℂ ⟶ Z)) (σ : F →+* ℂ) (τ : F →+* ℂ⸨X⸩)
    (hτ : ∀ x, τ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (σ x)))
    (hyt : y ≫ t = spMap τ) (hzt : ∀ᶠ w in upI, z w ≫ t = spMap σ)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : ⊤ ≤ (y ≫ g) ⁻¹ᵁ U)
    (hz : ∀ᶠ w in upI, ⊤ ≤ (z w ≫ g) ⁻¹ᵁ U)
    (hf : ∀ f : Γ(Y, U), ∀ᶠ w in upI, (valR (y ≫ g) U f, valR (z w ≫ g) U f) ∈ sumRing w)
    {V : Z.Opens} (hV : ⊤ ≤ y ⁻¹ᵁ V) :
    (∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ V) ∧
      ∀ f : Γ(Z, V), ∀ᶠ w in upI, (valR y V f, valR (z w) V f) ∈ sumRing w := by
  haveI : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) (UY := g ⁻¹ᵁ U) le_top
    le_top (by simp)).1 (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hU)
  have hy' : ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ U) := hy
  have hz' : ∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ (g ⁻¹ᵁ U) := hz
  refine eventually_of_affine y z (hU.preimage g) hy' hz' (fun r => ?_) hV
  have hr := (CommRingCat.closure_range_union_range_eq_top_of_isPushout po).ge (Subring.mem_top r)
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · filter_upwards [hz', hf a] with w h1 h2
      rwa [valR_appLE _ _ _ hy', valR_appLE _ _ _ h1]
    · obtain ⟨b, rfl⟩ :=
        (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv.surjective b
      filter_upwards [hz', hzt] with w h1 h2
      rw [valR_appLE _ _ _ hy', valR_appLE _ _ _ h1, hyt, h2]
      have e1 := valR_specMap (CommRingCat.ofHom τ) b
      have e2 := valR_specMap (CommRingCat.ofHom σ) b
      have e3 : (τ b, σ b) ∈ sumRing w := by
        rw [hτ]
        exact mem_sumRing_coe.2 (hasSum_C _ _)
      exact (congrArg (· ∈ sumRing w) (congrArg₂ Prod.mk e1 e2)).mpr e3
  | zero =>
    filter_upwards [hz'] with w h1
    rw [valR_zero _ _ hy', valR_zero _ _ h1]
    exact zero_mem _
  | one =>
    filter_upwards [hz'] with w h1
    rw [valR_one _ _ hy', valR_one _ _ h1]
    exact one_mem _
  | add a b _ _ ha hb =>
    filter_upwards [hz', ha, hb] with w h1 h2 h3
    rw [valR_add _ _ hy', valR_add _ _ h1]
    exact add_mem_sumRing h2 h3
  | neg a _ ha =>
    filter_upwards [hz', ha] with w h1 h2
    rw [valR_neg _ _ hy', valR_neg _ _ h1]
    exact neg_mem_sumRing h2
  | mul a b _ _ ha hb =>
    filter_upwards [hz', ha, hb] with w h1 h2 h3
    rw [valR_mul _ _ hy', valR_mul _ _ h1]
    exact mul_mem_sumRing h2 h3
end GlobalTheory.ArcPoint
