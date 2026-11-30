-- Prove2me | solution 1 for GlobalTheory.ArcLie.frame_matrix_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:47.14237+00:00
-- url     : https://prove2.me/submissions/f126b82e-1a4f-4dd6-944c-938b4f65155b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_87.hex_ba.Thm_GlobalTheory_ArcLie_high_iff
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_ArcLie_Cv_congr
import Theorems.hex_4e.hex_68.Thm_GlobalTheory_ArcLie_cv_coeff
import Theorems.hex_12.hex_9d.Thm_GlobalTheory_ArcLie_le_iff_fst
import Theorems.hex_1e.hex_5c.Thm_GlobalTheory_ArcLie_cv_chart
import Theorems.hex_30.hex_3e.Thm_GlobalTheory_ArcLie_ptF_congr
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_ArcLie_lf_le_iff
import Theorems.hex_68.hex_54.Thm_GlobalTheory_ArcLie_snd_lf_comb
import Theorems.hex_df.hex_36.Thm_GlobalTheory_ArcLie_lf_congr
import Theorems.hex_b2.hex_5d.Thm_GlobalTheory_ArcLie_lf_map
import Theorems.hex_12.hex_57.Thm_GlobalTheory_ArcLie_sep
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_ArcLie_thick_base
import Theorems.hex_84.hex_2f.Thm_GlobalTheory_ArcLie_arc_lf
import Theorems.hex_d5.hex_c3.Thm_GlobalTheory_ArcLie_exists_exp_lift
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_6d.hex_e8.Thm_GlobalTheory_Conv_sumsAt_iff
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
namespace GlobalTheory.ArcLie
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) [Algebra c.F ℂ⸨X⸩] (y : FrPt Xo c ℂ⸨X⸩) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR ℂ)) (th : a.D₀.P.L.Sec) (z : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Fin g → ℂ)) (p : TRing c.F) (j : Sp p.R ⟶ Xo.XF c) (y₀ : FrPt Xo c p.R) (φ : p.R →ₐ[c.F] ℂ⸨X⸩) (y₁ : FrPt Xo c ℂ⸨X⸩) (G : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ⸨X⸩) (s : ℂ⸨X⸩), (∀ x : c.F, algebraMap c.F ℂ⸨X⸩ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (R := ℂ) (σ x))) → χ ≫ Y.s = spMap (PowerSeries.C (R := ℂ)) ≫ spMap (σ.comp β) → Mono (spMap β) → IsArcFr W e th (HahnSeries.ofPowerSeries ℤ ℂ) y → (∀ τ k, AnVec Ha (e τ k) (z τ k)) → OpenChart j y₀ → FrMap φ y₀ y₁ → FrChg G s y₁ y → ∃ T : ℝ, ∀ w : ℂ, T < w.im → ∀ (ψ : p.R →ₐ[c.F] CAt σ) (yw₁ yw : FrPt Xo c (CAt σ)) (Gw : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (CAt σ)) (sw : CAt σ), (∀ f : p.R, HasSum (fun m : ℤ => (φ f).coeff m * eTwoPi w ^ m) (toC (ψ f))) → FrMap ψ y₀ yw₁ → AnLie Fu Ha.i (Ha.Pw w) yw z → FrChg Gw sw yw₁ yw → ∀ τ i k, HasSum (fun m : ℤ => (G τ i k).coeff m * eTwoPi w ^ m) (toC (Gw τ i k)) := by
  intro _ _ E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha _ y e th z p j y₀ φ y₁ G s halg hχ hβ hy hz _ hφ hG
  let Ω : Type := {q : ℂ × (p.R →ₐ[c.F] CAt σ) × FrPt Xo c (CAt σ) × FrPt Xo c (CAt σ) ×
      (∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (CAt σ)) × CAt σ //
    (∀ f : p.R, HasSum (fun m : ℤ => (φ f).coeff m * eTwoPi q.1 ^ m) (toC (q.2.1 f))) ∧ FrMap q.2.1 y₀ q.2.2.1 ∧
      AnLie Fu Ha.i (Ha.Pw q.1) q.2.2.2.1 z ∧ FrChg q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.1 q.2.2.2.1}
  let pw : Ω → ℂ := fun ω => ω.1.1
  suffices hs : ∀ τ i k, Cv pw (G τ i k) (fun ω => toC (ω.1.2.2.2.2.1 τ i k)) by
    obtain ⟨T, hT⟩ := high_iff.1 (Filter.eventually_all.2 fun τ => Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun k => hs τ i k)
    exact ⟨T, fun w hw ψ yw₁ yw Gw sw h1 h2 h3 h4 => hT ⟨(w, ψ, yw₁, yw, Gw, sw), h1, h2, h3, h4⟩ hw⟩
  intro τ i
  obtain ⟨v, hv, hvy⟩ := arc_lf σ halg hχ hy τ i
  let v' : Sp (DualNumber (PowerSeries ℂ)) ⟶ Y.t.G.left := (show Sp _ ⟶ _ from v.left) ≫ W.m.φ
  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y.t.G.left) (U := ⊤)
    (x := (spMap (TrivSqZeroExt.fstHom (PowerSeries ℂ) (PowerSeries ℂ) (PowerSeries ℂ)).toRingHom ≫ v') (IsLocalRing.closedPoint (PowerSeries ℂ))) trivial
  have hvV : ⊤ ≤ v' ⁻¹ᵁ V := (le_iff_fst v' V).2
    (Scheme.preimage_eq_top_of_closedPoint_mem (R := CommRingCat.of (PowerSeries ℂ)) _ hpV).ge
  have hyV : ⊤ ≤ unitAt Y (ptF y₁) ⁻¹ᵁ V := by
    rw [← ptF_congr hG.1, ← lf_le_iff Y y _ (y.tan τ i), hvy]
    exact TanDeriv.comp_top_le _ _ _ hvV
  let ψ : Ω → (p.R →+* ℂ) := fun ω => ω.1.2.1.toRingHom
  have hψ : ∀ r, Cv pw (φ.toRingHom r) (fun ω => ψ ω r) := fun r => Filter.Eventually.of_forall fun ω => ω.2.1 r
  have e₁ : ∀ k, lf Y y₁ _ (y₁.tan τ k) ≫ Y.m.φ = spMap (dualMap φ.toRingHom) ≫ lf Y y₀ _ (y₀.tan τ k) ≫ Y.m.φ :=
    fun k => by rw [lf_map Y hφ, Category.assoc]
  have e₂ : ∀ (ω : Ω) k, (show Sp (DualNumber ℂ) ⟶ _ from lf (S := CAt σ) Y ω.1.2.2.1 _ (ω.1.2.2.1.tan τ k) ≫ Y.m.φ) =
      spMap (dualMap (ψ ω)) ≫ lf Y y₀ _ (y₀.tan τ k) ≫ Y.m.φ :=
    fun ω k => (congrArg (· ≫ Y.m.φ) (lf_map Y ω.2.2.1 τ k)).trans (Category.assoc _ _ _)
  have hch := fun (f : Γ(Y.t.G.left, V)) k => cv_chart (lf Y y₀ _ (y₀.tan τ k) ≫ Y.m.φ) V f φ.toRingHom ψ hψ
    (e₁ k ▸ (lf_le_iff Y y₁ _ (y₁.tan τ k) V).2 hyV)
  have hwV : ∀ᶠ ω in high pw, ⊤ ≤ unitAt Y (ptF ω.1.2.2.1) ⁻¹ᵁ V :=
    (hch 0 i).1.mono fun ω hω => (lf_le_iff Y _ _ (ω.1.2.2.1.tan τ i) V).1 (by rw [← e₂] at hω; exact hω)
  refine cv_coeff (F := Γ(Y.t.G.left, V))
    (A := fun f k => (valR (lf Y y₁ _ (y₁.tan τ k) ≫ Y.m.φ) V f).snd)
    (B := fun f => (valR (lf Y y _ (y.tan τ i) ≫ Y.m.φ) V f).snd)
    (Aw := fun f k ω => toC (valR (lf Y ω.1.2.2.1 _ (ω.1.2.2.1.tan τ k) ≫ Y.m.φ) V f).snd)
    (Bw := fun f ω => toC (valR (lf Y ω.1.2.2.2.1 _ (ω.1.2.2.2.1.tan τ i) ≫ Y.m.φ) V f).snd)
    (fun f => ?_) (sep Y y₁ τ hV hyV) (fun f k => ?_) (fun f => ?_) (fun f => ?_)
  · rw [lf_congr Y hG.1 _ (hG.1 ▸ y.tan τ i)]
    exact snd_lf_comb Y y₁ τ _ _ _ (hG.2.1 τ i) V hyV f
  · have h1 := (hch f k).2
    rw [← e₁] at h1
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    rw [← e₂]
    rfl
  · obtain ⟨T, hT⟩ := Ha.diff (z τ i) (e τ i) v V f (hz τ i).1 (hz τ i).2
      (fun n ρ κ vn h1 h2 h3 h4 h5 => hv n ρ κ vn h1 h2 h3 h4 (thick_base _ n v ρ vn h1 h5) h5) hvV
    have hB : (valR (lf Y y _ (y.tan τ i) ≫ Y.m.φ) V f).snd = HahnSeries.ofPowerSeries ℤ ℂ (valR v' V f).snd := by
      rw [hvy, HolHom.valR_spMap _ _ _ hvV]
      simp [dualMap]
    rw [hB]
    filter_upwards [high_iff.2 ⟨T, fun _ h => h⟩, high_iff.2 ⟨Ha.T, fun _ h => h⟩, hwV] with ω h1 h2 h3
    obtain ⟨xF, hx, hd⟩ := exists_exp_lift Y Fu Ha.i _ (Ha.period _ h2) _ z ω.2.2.2.1
    have h4 : ⊤ ≤ (lf Y ω.1.2.2.2.1 _ (ω.1.2.2.2.1.tan τ i) ≫ Y.m.φ) ⁻¹ᵁ V := by
      rw [lf_le_iff, ptF_congr ω.2.2.2.2.1]
      exact h3
    have h5 := (FibreDeriv.isDerivAt0_comp (hd τ i) Y.m.φ).2 V h4 f
    have h6 := Conv.sumsAt_iff.1 (hT _ h1 xF hx)
    rw [← h5] at h6
    rw [HolHom.valR_eq _ _ h4]
    exact h6
  · filter_upwards [hwV] with ω h3
    have hGw := ω.2.2.2.2
    rw [lf_congr Y hGw.1 _ (hGw.1 ▸ ω.1.2.2.2.1.tan τ i)]
    exact snd_lf_comb Y ω.1.2.2.1 τ _ _ _ (hGw.2.1 τ i) V h3 f
end GlobalTheory.ArcLie
