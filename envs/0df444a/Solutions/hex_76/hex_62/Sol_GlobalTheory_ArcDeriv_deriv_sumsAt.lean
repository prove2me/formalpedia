-- Prove2me | solution 1 for GlobalTheory.ArcDeriv.deriv_sumsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:02.583594+00:00
-- url     : https://prove2.me/submissions/43abbcff-95e9-4ed5-b9c3-1e55582e8ee7

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_94.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSumsAtHalfCurveFraction
import Definitions.hex_5c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqSpMapOfInjective
import Definitions.hex_e4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDerivStatement
import Definitions.hex_f4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTangentConstantCoordsGenericFibreStatement
import Definitions.hex_11.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIffStatement
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExponentialFamilyDerivSumsAtPeriod
import Theorems.hex_4e.hex_6f.Thm_GlobalTheory_ArcDeriv_dual_inl
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_ArcDeriv_dual_eps
import Theorems.hex_5b.hex_5e.Thm_GlobalTheory_ArcDeriv_snd_dual
import Theorems.hex_31.hex_ca.Thm_GlobalTheory_ArcDeriv_dual_comp
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_ArcDeriv_sumsAt_fderiv
import Theorems.hex_e9.hex_a1.Thm_GlobalTheory_ArcDeriv_isTanPt_iff
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_HolHom_isHolTo_ex
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_T_isTangent_constant_coords_generic_fibre
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_T_tangent_constant_direction_specialises_deriv
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcDeriv
open TrivSqZeroExt HolHom
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace GlobalTheory.ArcDeriv
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (bF : c.F →+* ℂ) (a : ArcIn D l β ℂ (bF.comp β)) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (Λ : GtAn a) (C : Chain W Λ) (Γ : Germs) (Ψ : SpecPts C.Φ Γ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (bF.comp (IntermediateField.inclusion c.le).toRingHom) ty) (laA laM : D.La → Λ.A.La) (K : Cmp Fu Λ.A Ψ.yw Ψ.pi laA laM), AnFin Λ.A → C.Φ.Rational → ∀ (z₀ : Fin g → ℂ) (ν : Out.GtPt a.D₀ (epsR ℂ)) (v : epsR (PowerSeries ℂ) ⟶ W.t.G) (V : Y.t.G.left.Opens) (f : Γ(Y.t.G.left, V)), DiffHyp W (fun z => Λ.ex0 (K.h.symm z)) z₀ ν v → ⊤ ≤ (v.left ≫ W.m.φ) ⁻¹ᵁ V → ∃ T' : ℝ, ∀ w : ℂ, T' < w.im → ∀ xF : (Fin g → ℂ) → (Sp ℂ ⟶ Y.oF.t.G.left), (∀ z, xF z ≫ Y.m0.toSABMap.φ = (Fu.ex K.i (K.Pw w) z).left ∧ xF z ≫ Y.oF.t.G.hom ≫ pullback.snd _ _ = spMap bF) → SumsAt (TrivSqZeroExt.snd (valR (A := DualNumber (PowerSeries ℂ)) (v.left ≫ W.m.φ) V f)) w (fderiv ℂ (fun z => valAt' (xF z ≫ Y.m.φ) V f) 0 z₀) := by
  intro hL hL₂ E _ _ _ H _ D l Xo c O _ β Y _ _ bF a χ W Λ C Γ Ψ g ty Fu laA laM K hA hΦ z₀ ν v V f hd hV
  let ρ := dualMapR (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)
  have hW : (spMap ρ ≫ v.left) ≫ W.t.G.hom = spMap (algebraMap ℂ⸨X⸩ _) ≫ gen := by
    rw [Category.assoc, Over.w v]
    exact (spMap_comp _ _).symm.trans ((congrArg spMap (dual_comp _)).trans (spMap_comp _ _))
  have tW : IsTanPt C.ΦW (K.h.symm z₀) (spMap ρ ≫ v.left) :=
    ⟨pullback.lift _ _ hW, T.isTangent_constant_coords_generic_fibre hL hL₂ E H D l Xo c O β Y _ a χ W Λ C.Ξ C.ΦW g K.h z₀ ν v ρ _ C.isGen hd
      (dual_inl _) (dual_eps _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  have tY := (isTanPt_iff C.rig₂.1 C.rel₂ _ hW).1 tW
  have hY : ((spMap ρ ≫ v.left) ≫ W.m.φ) ≫ Y.t.G.hom = (spMap (algebraMap ℂ⸨X⸩ _) ≫ C.yF) ≫ Y.j := by
    rw [Category.assoc, W.m.cart.1.w, ← Category.assoc, hW, Category.assoc, Category.assoc, C.yF_j]
  obtain ⟨n, n1, n2⟩ : ∃ n : Sp (DualNumber ℂ⸨X⸩) ⟶ Y.oF.t.G.left, n ≫ Y.m.φ = (spMap ρ ≫ v.left) ≫ W.m.φ ∧
      n ≫ Y.oF.t.G.hom = spMap (algebraMap ℂ⸨X⸩ _) ≫ C.yF :=
    ⟨Y.m.cart.1.lift _ _ hY, Y.m.cart.1.lift_fst _ _ _, Y.m.cart.1.lift_snd _ _ _⟩
  have tF := (isTanPt_iff C.rig₁.1 C.rel₁ _ n2).2 (n1 ▸ tY)
  obtain ⟨νU, tU, eU⟩ := (isTanPt_iff C.rig₀.1 C.rel₀ _ n2).1 tF
  have := Xo.smooth
  have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
  have : IsLocallyNoetherian Xo.X := LocallyOfFiniteType.isLocallyNoetherian Xo.s
  obtain ⟨T₀, -, h₀⟩ := T.tangent_constant_direction_specialises_deriv hL hL₂ E H D l _ _ Xo.X Xo.s Xo.univ Λ.A _ C.Φ Γ Ψ hA hΦ _ νU tU
  have HP : IsPullback Y.m0.toSABMap.φ (Y.oF.t.G.hom ≫ pullback.snd _ _) (Xo.univ.t.G.hom ≫ Xo.s)
      (spMap (IntermediateField.inclusion c.le).toRingHom) :=
    Y.m0.toSABMap.cart.1.paste_vert (IsPullback.of_hasPullback _ _)
  refine sumsAt_fderiv HP bF Y.m.φ V f Γ z₀ n (by rw [reassoc_of% n2, C.yF_over]) ?_ _ ?_ (T := Ψ.T)
    (T₀ := max T₀ K.T) (Ψ.yT ≫ eSec Xo.univ.t.G) ?_ (fun w z => (Fu.ex K.i (K.Pw w) z).left) fun w hw hw' => ?_
  · rw [n1, Category.assoc]
    exact fun x _ => hV (x := spMap ρ x) trivial
  · rw [n1, Category.assoc, valR_spMap _ _ _ hV, snd_dual]
  · rw [← eU, reassoc_of% tU.2.1, fib, pullback.lift_fst, map_zero_eq_one C.Φ.add, reassoc_of% Ψ.yT_gen]
    rfl
  have hK : K.T < w.im := (le_max_right _ _).trans_lt hw'
  have hP := K.period w hK
  obtain ⟨νt, -, b1, b2⟩ := h₀ w hw ((le_max_left _ _).trans_lt hw')
  obtain ⟨b2, b3⟩ := b2 (dualMapR (Γ.ev w).toRingHom) (dual_inl _) (dual_eps _)
  have ex : ∀ z, (Fu.ex K.i (K.Pw w) z).left = (Ψ.pi w (K.h.symm z)).left := fun z => by
    rw [← K.ex_eq w hK, K.h.apply_symm_apply]
  refine ⟨holAt_of_isHolTo (isHolTo_ex Fu K.i hP) trivial, ?_, νt, (b1 _ (dual_inl _) (dual_eps _)).trans eU, ?_,
    fun U hU k => ?_⟩
  · rw [map_zero_eq_one (Fu.ex_add K.i _ hP), ← Category.assoc, ← Ψ.yw_eq w hw, ← K.u_eq w hK]
    rfl
  · beta_reduce
    rw [b2, ex, map_zero]
  · simp only [ex, map_zero] at hU ⊢
    rw [b3 U k hU]
    have := K.h.symm.comp_right_fderiv (f := fun v => valAt' (Ψ.pi w v).left U k) (x := 0)
    rw [map_zero] at this
    exact (congrArg (· z₀) this).symm
end GlobalTheory.ArcDeriv
