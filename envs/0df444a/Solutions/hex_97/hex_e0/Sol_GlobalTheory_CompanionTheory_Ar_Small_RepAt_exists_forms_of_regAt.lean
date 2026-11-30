-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.RepAt.exists_forms_of_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:16:12.151585+00:00
-- url     : https://prove2.me/submissions/94d5d698-f974-4df3-ae68-b468fdff7e62

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_50.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentres
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_fe.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordField
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Definitions.hex_e1.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_value_ne_zero
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_form_mono
import Theorems.hex_bd.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_aeval_mono
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_inChart_of_coords
import Theorems.hex_e4.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_exists_form_of_mem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_e9.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_mul
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.RepAt
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.Small.RepAt
theorem _root_.solution (tie : CoordTie ℤ ξ fun c' : ∀ k, J k => ∏ k, y ⟨k, c' k⟩)
    (hz : genPt ξ ⤳ centre z) (hw : CoordsAt ξ y z w) (c : ∀ k, J k) (hc : ∀ k, IsUnit (w ⟨k, c k⟩))
    (a : K → ℤ) (ε : Ω) (hρ : ε * ∏ k, y ⟨k, c k⟩ ^ (-a k) ∈ regAt ξ ⟨centre z, hz⟩) :
    ∃ (dg dh : K → ℕ) (G Hf : MRing J), IsMultiHomog G dg ∧ IsMultiHomog Hf dh ∧
      (∀ k, (dg k : ℤ) = dh k + a k) ∧ aeval y G = ε * aeval y Hf ∧ aeval y Hf ≠ 0 ∧ aeval w Hf ≠ 0 := by
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (hc k)).1
  have hM : ∏ k, y ⟨k, c k⟩ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hy k
  have hW : ∏ k, w ⟨k, c k⟩ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hc k).ne_zero
  obtain ⟨s, hs, hsu, hsρ⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ _ tie c ⟨centre z, hz⟩
    (inChart_of_coords hz hw c hc) _).1 hρ
  obtain ⟨r, d, S, hr, fS, yS, wS⟩ := exists_form_of_mem hz hw c hc hs
  obtain ⟨-, e, G₀, -, fG, yG, -⟩ := exists_form_of_mem hz hw c hc hsρ
  have hr0 : r ≠ 0 := value_ne_zero tie.gen hr fun _ => hsu
  have ep : ∀ k, y ⟨k, c k⟩ ^ (-a k) * y ⟨k, c k⟩ ^ (a k).toNat = y ⟨k, c k⟩ ^ (-a k).toNat := by
    intro k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hy k)]
    congr 1
    omega
  have ep' : (∏ k, y ⟨k, c k⟩ ^ (-a k)) * ∏ k, y ⟨k, c k⟩ ^ (a k).toNat = ∏ k, y ⟨k, c k⟩ ^ (-a k).toNat := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => ep k
  refine ⟨(fun _ => e) + (fun _ => d) + fun k => (a k).toNat, (fun _ => d) + (fun _ => e) + fun k => (-a k).toNat,
    G₀ * mono c (fun _ => d) * mono c (fun k => (a k).toNat),
    S * mono c (fun _ => e) * mono c (fun k => (-a k).toNat),
    form_mul (form_mul fG (form_mono c _)) (form_mono c _), form_mul (form_mul fS (form_mono c _)) (form_mono c _),
    fun k => ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    have h1 : (((a k).toNat : ℕ) : ℤ) - (((-a k).toNat : ℕ) : ℤ) = a k := by omega
    linarith
  · simp only [map_mul, yG, yS, aeval_mono, Finset.prod_pow]
    rw [← ep']
    ring
  · simp only [map_mul, yS, aeval_mono, Finset.prod_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsu.1 (pow_ne_zero _ hM)) (pow_ne_zero _ hM))
      (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hy k))
  · simp only [map_mul, wS, aeval_mono, Finset.prod_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 (pow_ne_zero _ hW)) (pow_ne_zero _ hW))
      (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k).ne_zero)
end GlobalTheory.CompanionTheory.Ar.Small.RepAt
