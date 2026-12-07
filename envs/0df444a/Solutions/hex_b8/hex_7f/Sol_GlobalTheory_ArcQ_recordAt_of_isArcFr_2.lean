-- Prove2me | solution 2 for GlobalTheory.ArcQ.recordAt_of_isArcFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:37.283588+00:00
-- url     : https://prove2.me/submissions/5e0c9b99-1525-44fa-aa65-c7555d0ed070

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChangeStatement
import Definitions.hex_77.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointIntegralOpenDiscStatement
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Definitions.hex_e0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFactorOfMemRange
import Definitions.hex_0f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecordAtOfIsArcFr
import Theorems.hex_be.hex_63.Thm_GlobalTheory_ArcQ_RecFr_mem_of_nval_nonneg
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_ArcQ_RecFr_exists_index
import Theorems.hex_a2.hex_d8.Thm_GlobalTheory_ArcQ_RecFr_isUnit_of_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_f9.hex_ce.Thm_GlobalTheory_ArcQ_IntChg_integral_of_frChg
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_70.hex_23.Thm_GlobalTheory_ArcQ_evR_natural_weight_scaling
import Theorems.hex_ed.hex_76.Thm_GlobalTheory_ArcQ_eval_factors_through_cdvr
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8a.hex_06.Thm_GlobalTheory_Frames_frChg_calculus
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1e.hex_21.Thm_GlobalTheory_LetterDenom_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c6.hex_b0.Thm_GlobalTheory_T_arcFramedPoint_unique_and_baseChange
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_T_arc_framedPoint_integral_open_disc
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcQ
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), GlobalTheory.Reg.EvLaws Xo c → ∀ (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra c.F K₁] (d : ArcDatum Xo c K₁) (w : HeightOneSpectrum (𝓞 K₁)) (Z : FinSite K₁ w) (Dv : DvrFrame d w Z) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (b : O →+* Dv.Tv.V) (aw : ArcIn Dw l β Dv.Tv.V b) (χ : Sp (PowerSeries Dv.Tv.V) ⟶ Y.X) (W : Wit Y aw χ) (ρ : (E →+* ℂ) → (𝓞 E →+* Dv.Tv.V)) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt aw.D₀ (epsR Dv.Tv.V)) (th : aw.D₀.P.L.Sec) (y₀ : FrPt Xo c (ArcSR Dw Dv.Tv.V Dv.ϖ)) (la : HeightOneSpectrum (𝓞 c.F)) (eL : ℕ), SiteAlg Z Dv.Tv Dv.ιT → OverLa la Dv.Tv.V (Dv.io.comp (algebraMap c.F K₁)) eL → (∀ τ x, algebraMap Dv.Tv.V Dv.Tv.Fr (ρ τ x) = Dv.io (algebraMap c.F K₁ (embK c τ x))) → (∀ (x : c.F) (v : Dv.Tv.V) (n : ℕ), (Dv.io.comp (algebraMap c.F K₁)) x * algebraMap Dv.Tv.V Dv.Tv.Fr Dv.ϖ ^ n = algebraMap Dv.Tv.V Dv.Tv.Fr v → algebraMap c.F (ArcSR Dw Dv.Tv.V Dv.ϖ) x * arcιR Dw Dv.Tv.V Dv.ϖ (PowerSeries.C (R := Dv.Tv.V) Dv.ϖ) ^ n = arcιR Dw Dv.Tv.V Dv.ϖ (PowerSeries.C (R := Dv.Tv.V) v)) → PushInvertible Y.t.G Y.t.PP.L → ArcBasis W ρ e → ThNZ th → Mono Y.j → IsArcFr W e th (arcιR Dw Dv.Tv.V Dv.ϖ) y₀ → FrChg (letMR Dw Dv.Tv.V Dv.ϖ) 1 y₀ Dv.yR → ∀ a n, RecordAt Dv (intAt Xo c a n la) := by
  intro hL hL2 E _ _ _ H Dw l Xo c hev K₁ _ _ _ d w Z Dv O _ β Y b aw χ W ρ e th y₀ la eL hS hO hρ hpin hP hB hth hmono hy hchg
    a n F hF t ht Yv hYv hdet ev hev1 hev2
  classical
  obtain ⟨T', j, i', hfin, hloc, hj, hnorm, hs⟩ := hS (insert t (Finset.univ.image Yv)) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨Or.inr ht, (Z.S_disc _ ht).2.le⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨Or.inl (hYv x).1, (hYv x).2⟩)
  obtain ⟨t', ht'⟩ := hs t (Finset.mem_insert_self _ _)
  choose Y' hY' using fun x => hs (Yv x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hϖ : Dv.ϖ ≠ 0 := Dv.ϖ_irr.ne_zero
  obtain ⟨e₀, e₁, he₀, he₁, he₁X, hev'⟩ := GlobalTheory.ArcQ.eval_factors_through_cdvr E H Dw Dv.Tv T' Dv.ϖ Z.K Dv.ιT j i' hϖ hj hnorm t' Y' ev
    (ht' ▸ (Z.S_disc _ ht).2) (fun p => by rw [ht']; exact hev1 p) (fun x => by rw [hY']; exact hev2 x)
  have hinj : Function.Injective ((algebraMap T'.V T'.Fr).comp j) := by
    intro x y hxy
    have := congrArg i' hxy
    simp only [RingHom.comp_apply, hj] at this
    exact IsFractionRing.injective _ _ (Dv.ιT.injective this)
  let i : Dv.Tv.Fr →+* T'.Fr := IsFractionRing.lift hinj
  have hi : ∀ v, i (algebraMap Dv.Tv.V Dv.Tv.Fr v) = algebraMap T'.V T'.Fr (j v) := fun v =>
    IsFractionRing.lift_algebraMap hinj v
  obtain ⟨r, hr, hri⟩ := RecFr.exists_index j i hi
  let io' : c.F →+* T'.Fr := i.comp (Dv.io.comp (algebraMap c.F K₁))
  have hO' : OverLa la T'.V io' (r * eL) := hO.bc i hr hri
  letI := io'.toAlgebra
  have he₁C : ∀ v, e₁ (arcιR Dw Dv.Tv.V Dv.ϖ (PowerSeries.C (R := Dv.Tv.V) v)) = algebraMap T'.V T'.Fr (j v) :=
    fun v => (RingHom.congr_fun he₁ _).trans (congrArg (algebraMap T'.V T'.Fr) (RingHom.congr_fun he₀ v))
  have hcomm : ∀ x : c.F, e₁ (algebraMap c.F _ x) = io' x := by
    intro x
    obtain ⟨v, m, hv⟩ : ∃ (v : Dv.Tv.V) (m : ℕ), (Dv.io.comp (algebraMap c.F K₁)) x *
        algebraMap Dv.Tv.V Dv.Tv.Fr Dv.ϖ ^ m = algebraMap Dv.Tv.V Dv.Tv.Fr v := by
      obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := Dv.Tv.V) ((Dv.io.comp (algebraMap c.F K₁)) x)
      obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hq) Dv.ϖ_irr
      refine ⟨p * ((u⁻¹ : Dv.Tv.Vˣ) : Dv.Tv.V), m, ?_⟩
      have h1 : algebraMap Dv.Tv.V Dv.Tv.Fr Dv.ϖ ≠ 0 := by simpa using hϖ
      have h2 : algebraMap Dv.Tv.V Dv.Tv.Fr u ≠ 0 := by simp
      rw [← hpq, map_mul, map_mul, map_pow, map_units_inv]
      field_simp
    have h1 := congrArg e₁ (hpin x v m hv)
    have h2 := congrArg i hv
    rw [map_mul, map_pow, he₁C, he₁C] at h1
    rw [map_mul, map_pow, hi, hi, ← h1] at h2
    have h3 : algebraMap T'.V T'.Fr (j Dv.ϖ) ≠ 0 := fun h => hϖ (hinj (h.trans (map_zero _).symm))
    exact (mul_right_cancel₀ (pow_ne_zero _ h3) h2).symm
  let φ : ArcSR Dw Dv.Tv.V Dv.ϖ →ₐ[c.F] T'.Fr := { e₁ with commutes' := hcomm }
  obtain ⟨z₀, hz₀⟩ := hev.bc _ _ φ y₀
  obtain ⟨z₁, hz₁⟩ := hev.bc _ _ φ Dv.yR
  have hA : IsArcFr W e th ((algebraMap T'.V T'.Fr).comp e₀) z₀ := by
    rw [← he₁]
    have key := (GlobalTheory.T.arcFramedPoint_unique_and_baseChange hL hL2 E H Dw l Xo c O β Y Dv.Tv.V b aw χ W e th hth _ _ y₀ hy).2
    first
      | exact key hmono _ φ z₀ hz₀
      | exact key _ φ z₀ hz₀
  have hI₀ : Integral T' io' z₀ := by
    have key := GlobalTheory.T.arc_framedPoint_integral_open_disc hL hL2 E H Dw l Xo c O β Y Dv.Tv.V b aw χ W ρ e th hB hth hP
    have h1 : Function.Injective (e₀.comp (PowerSeries.C (R := Dv.Tv.V))) := by
      rw [he₀]; exact Function.Injective.of_comp (f := algebraMap T'.V T'.Fr) hinj
    have h2 : ∀ τ x, io' (embK c τ x) = algebraMap T'.V T'.Fr (e₀ (PowerSeries.C (R := Dv.Tv.V) (ρ τ x))) :=
      fun τ x => by
        rw [show e₀ (PowerSeries.C (R := Dv.Tv.V) (ρ τ x)) = j (ρ τ x) from RingHom.congr_fun he₀ _, ← hi, hρ]
        rfl
    exact key T' io' e₀ h1 h2 z₀ hA
  have hc := ((GlobalTheory.Frames.frChg_calculus E H Dw l Xo c (ArcSR Dw Dv.Tv.V Dv.ϖ)).2.2.1 T'.Fr φ _ _ y₀ Dv.yR z₀ z₁ hchg hz₀).1 hz₁
  let f : T'.V →+* Z.K := i'.comp (algebraMap T'.V T'.Fr)
  have hf : ∀ v, ‖f v‖ ≤ 1 := fun v => (hnorm _).2 ⟨v, rfl⟩
  have finj : Function.Injective f := i'.injective.comp (IsFractionRing.injective _ _)
  let g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T'.V := fun τ => Matrix.of fun p q => Y' ⟨τ, p, q⟩
  have hg : IsUnit (∏ τ, (g τ).det) := by
    refine RecFr.isUnit_of_norm f hf ?_ finj ?_
    · rintro x hx ⟨v, hv⟩
      have hx' : x = i' (algebraMap T'.V T'.Fr v)⁻¹ := by
        rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hv
      obtain ⟨u, hu⟩ := (hnorm _).1 (hx' ▸ hx)
      exact ⟨u, by rw [hx', ← hu]; rfl⟩
    · rw [← hdet, map_prod]
      congr 2
      funext τ
      rw [RingHom.map_det]
      congr 1
      ext p q
      exact hY' _
  have hI₁ : Integral T' io' z₁ := by
    refine GlobalTheory.ArcQ.IntChg.integral_of_frChg E H Dw l Xo c T' io' g 1 (fun τ => ?_) isUnit_one z₀ z₁ ?_ hI₀
    · exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun τ => (g τ).det) (Finset.mem_univ τ)) hg
    · have e1 : (fun τ => (g τ).map (algebraMap T'.V T'.Fr)) = fun τ => (letMR Dw Dv.Tv.V Dv.ϖ τ).map φ := by
        funext τ
        ext p q
        exact (he₁X ⟨τ, p, q⟩).symm
      rw [e1, map_one]
      rwa [map_one] at hc
  let yI : IntFr Xo c T' io' := ⟨z₁, hev.test _ z₁, hI₁⟩
  have h0 : 0 ≤ nval T'.V (r * eL) (evI yI F) :=
    hF.2 _ ⟨PtV.mk (cls := Formalism.L2.PjFree.algCls Xo c) (lies := fun _ _ _ _ => True) la hO' yI hfin () trivial, rfl⟩
  haveI := (GlobalTheory.LetterDenom.main E H Dw Dv.Tv Dv.ϖ hϖ).1
  have hnat := (GlobalTheory.ArcQ.evR_natural_weight_scaling E H Dw l Xo c hev a n F hF.1 (ArcSR Dw Dv.Tv.V Dv.ϖ)).1 T'.Fr φ Dv.yR z₁ hz₁
  rw [← hev']
  have := (hnorm _).2 (RecFr.mem_of_nval_nonneg hO'.1 h0)
  rw [show evI yI F = e₁ (evR Xo c F Dv.yR) from hnat] at this
  exact this
end GlobalTheory.ArcQ
