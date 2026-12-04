-- Prove2me | solution 1 for GlobalTheory.ArcDeriv.sumsAt_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:01.693282+00:00
-- url     : https://prove2.me/submissions/2d119871-7a72-43d7-ad74-4eae831eae74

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
import Theorems.hex_5b.hex_5e.Thm_GlobalTheory_ArcDeriv_snd_dual
import Theorems.hex_b4.hex_a9.Thm_GlobalTheory_ArcDeriv_fst_dual
import Theorems.hex_31.hex_ca.Thm_GlobalTheory_ArcDeriv_dual_comp
import Theorems.hex_3b.hex_94.Thm_GlobalTheory_ArcDeriv_dual_injective
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_ArcDeriv_fst_alg
import Theorems.hex_c7.hex_87.Thm_GlobalTheory_ArcDeriv_le_of_unit
import Theorems.hex_b8.hex_fc.Thm_GlobalTheory_ArcDeriv_exists_lift
import Theorems.hex_f8.hex_df.Thm_GlobalTheory_ArcDeriv_isDerivAt_of_fst
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_71.hex_44.Thm_GlobalTheory_Conv_halfCurve_eq
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_Conv_mem_convLaurent_iff_halfRing
import Theorems.hex_1c.hex_85.Thm_GlobalTheory_Conv_sumsAt_ev_of_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_2d.hex_38.Thm_GlobalTheory_HolHom_fst_constVec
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
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_LiftPoint_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_SpanFrame_exists_lift
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_4f.hex_0c.Thm_P2M_GlobalTheory_Conv_exists_valAt__halfCurve_23b766881e41
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
variable {K F : Type} [CommRing K] [CommRing F] {GX GF Z : Scheme.{0}} {p : GF ⟶ GX} {q : GF ⟶ Sp F}
  {t : GX ⟶ Sp K} {κ : K →+* F}
namespace GlobalTheory.ArcDeriv
theorem _root_.solution (H : IsPullback p q t (spMap κ)) (bF : F →+* ℂ) (φ : GF ⟶ Z) (U : Z.Opens) (f : Γ(Z, U))
    (Γ : Germs) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (z₀ : V) (n : Sp (DualNumber ℂ⸨X⸩) ⟶ GF)
    (hn : n ≫ q = spMap (algebraMap ℂ⸨X⸩ (DualNumber ℂ⸨X⸩)) ≫ spMap ((algebraMap ℂ ℂ⸨X⸩).comp bF))
    (hU : ⊤ ≤ (n ≫ φ) ⁻¹ᵁ U) (S : ℂ⟦X⟧) (hS : algebraMap ℂ⟦X⟧ ℂ⸨X⸩ S = snd (valR (n ≫ φ) U f))
    {T T₀ : ℝ} (o : Sp (Conv.halfRing T) ⟶ GX)
    (ho : spMap (Conv.halfRing T).val.toRingHom ≫ o = spMap (fstHom ℂ⸨X⸩ ℂ⸨X⸩ ℂ⸨X⸩).toRingHom ≫ n ≫ p)
    (e : ℂ → V → (Sp ℂ ⟶ GX))
    (he : ∀ (w : ℂ) (hw : T < w.im), T₀ < w.im → HolAt (e w) 0 ∧ e w 0 = spMap (Conv.ev T w hw).toRingHom ≫ o ∧
      ∃ ν : Sp (DualNumber (Γ.R w)) ⟶ GX, spMap (dualMapR (Γ.R w).val.toRingHom) ≫ ν = n ≫ p ∧
        IsDerivAt (e w) 0 z₀ (spMap (dualMapR (Γ.ev w).toRingHom) ≫ ν)) :
    ∃ T' : ℝ, ∀ w : ℂ, T' < w.im → ∀ c : V → (Sp ℂ ⟶ GF), (∀ z, c z ≫ p = e w z ∧ c z ≫ q = spMap bF) →
      SumsAt S w (fderiv ℂ (fun z => valAt' (c z ≫ φ) U f) 0 z₀) := by
  obtain ⟨o', o1, o2, o3⟩ := exists_lift H (Conv.halfRing T).val.toRingHom Subtype.val_injective o
    (spMap (fstHom ℂ⸨X⸩ ℂ⸨X⸩ ℂ⸨X⸩).toRingHom ≫ n) ((algebraMap ℂ (Conv.halfRing T)).comp bF)
    (by rw [ho, Category.assoc]) (by rw [Category.assoc, hn, fst_alg]; rfl)
  obtain ⟨T₁, hT₁, h₁, -⟩ := Conv.exists_valAt'_halfCurve (yT := o' ≫ φ) (U := U) rfl (by
    intro x _
    have h1 : ⊤ ≤ (spMap (algebraMap Conv.convLaurent ℂ⸨X⸩) ≫
        spMap (Conv.halfIncl T : Conv.halfRing T →+* Conv.convLaurent) ≫ o' ≫ φ) ⁻¹ᵁ U := by
      rw [← Category.assoc, ← spMap_comp]
      erw [reassoc_of% o3]
      exact fun y _ => hU (x := spMap _ y) trivial
    obtain rfl : x = spMap (algebraMap Conv.convLaurent ℂ⸨X⸩) (default : PrimeSpectrum ℂ⸨X⸩) :=
      Subsingleton.elim (α := PrimeSpectrum Conv.convLaurent) _ _
    exact h1 (x := (default : PrimeSpectrum ℂ⸨X⸩)) trivial)
  have key : ∀ w : ℂ, max T₀ T₁ < w.im → ∃ s : Γ.R w, (s : ℂ⸨X⸩) = algebraMap ℂ⟦X⟧ ℂ⸨X⸩ S ∧
      ∀ c : V → (Sp ℂ ⟶ GF), (∀ z, c z ≫ p = e w z ∧ c z ≫ q = spMap bF) →
        Γ.ev w s = fderiv ℂ (fun z => valAt' (c z ≫ φ) U f) 0 z₀ := by
    intro w hw
    have hw₁ : T₁ < w.im := (le_max_right _ _).trans_lt hw
    have hwT : T < w.im := hT₁.trans_lt hw₁
    obtain ⟨hol, e0, ν, ν1, ν2⟩ := he w hwT ((le_max_left _ _).trans_lt hw)
    obtain ⟨ν', a1, a2, a3⟩ := exists_lift H (dualMapR (Γ.R w).val.toRingHom) (dual_injective Subtype.val_injective)
      ν n ((algebraMap (Γ.R w) (DualNumber (Γ.R w))).comp ((algebraMap ℂ (Γ.R w)).comp bF)) ν1
      (by rw [hn, ← RingHom.comp_assoc, dual_comp, ← spMap_comp]; rfl)
    have hq : (spMap (dualMapR (Γ.ev w).toRingHom) ≫ ν') ≫ q = constVec (spMap bF) := by
      rw [Category.assoc, a2, ← spMap_comp, ← RingHom.comp_assoc, dual_comp, constVec, ← spMap_comp,
        RingHom.comp_assoc]
      congr 3
      exact RingHom.ext fun x => (Γ.ev w).commutes (bF x)
    have h0 : spMap (fstHom ℂ ℂ ℂ).toRingHom ≫ spMap (dualMapR (Γ.ev w).toRingHom) ≫ ν' =
        spMap (Conv.ev T w hwT).toRingHom ≫ o' := by
      refine H.hom_ext ?_ ?_
      · simp only [Category.assoc]
        rw [a1, ν2.1, e0, o1]
      · rw [Category.assoc, hq, fst_constVec, Category.assoc, o2, ← spMap_comp]
        congr 2
        exact RingHom.ext fun x => ((Conv.ev T w hwT).commutes (bF x)).symm
    have hz : ⊤ ≤ (spMap (Conv.ev T w hwT).toRingHom ≫ o' ≫ φ) ⁻¹ᵁ U := by
      have := h₁ w hw₁
      rwa [Conv.halfCurve_eq _ hwT] at this
    have hν : ⊤ ≤ (ν' ≫ φ) ⁻¹ᵁ U := by
      refine le_of_unit ((fstHom ℂ ℂ ℂ).toRingHom.comp (dualMapR (Γ.ev w).toRingHom)) (fun a ha => ?_) _ ?_
      · exact isUnit_iff_isUnit_fst.2 (Γ.unit w _ fun h => ha ((fst_dual _ a).trans h))
      · rw [spMap_comp, Category.assoc, reassoc_of% h0]
        exact hz
    refine ⟨snd (valR (ν' ≫ φ) U f), ?_, fun c hc => ?_⟩
    · rw [hS, ← a3, Category.assoc, valR_spMap _ _ _ hν, snd_dual]
      rfl
    · have ec : (fun z => c z ≫ p) = e w := funext fun z => (hc z).1
      have hd := isDerivAt_of_fst H (fun z => (hc z).2) (ec ▸ hol) (w := z₀)
        (v := spMap (dualMapR (Γ.ev w).toRingHom) ≫ ν') (by rw [ec, Category.assoc, a1]; exact ν2) hq
      have := (hd.comp φ).2 U (by beta_reduce; rw [← hd.1, h0, Category.assoc]; exact hz) f
      rw [← this, Category.assoc, valR_spMap _ _ _ hν, snd_dual]
      rfl
  obtain ⟨T₂, h₂⟩ : ∃ T₂, algebraMap ℂ⟦X⟧ ℂ⸨X⸩ S ∈ Conv.halfRing T₂ := by
    obtain ⟨s, hs, -⟩ := key (((max T₀ T₁ + 1 : ℝ) : ℂ) * Complex.I) (by simp)
    obtain ⟨T₃, hw₃, a, b, hb, hab⟩ := Γ.frac _ s
    have hb0 : (b : ℂ⸨X⸩) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h, map_zero])
    rw [← Conv.mem_convLaurent_iff_halfRing, ← hs, ← (eq_inv_mul_iff_mul_eq₀ hb0).2 hab |>.symm]
    exact mul_mem (Conv.convLaurent.inv_mem (Conv.halfRing_le_convLaurent _ b.2))
      (Conv.halfRing_le_convLaurent _ a.2)
  refine ⟨max (max T₀ T₁) T₂, fun w hw c hc => ?_⟩
  have hw₂ : T₂ < w.im := (le_max_right _ _).trans_lt hw
  obtain ⟨s, hs, h⟩ := key w ((le_max_left _ _).trans_lt hw)
  rw [← h c hc, show s = Subalgebra.inclusion (Γ.le T₂ w hw₂) ⟨_, h₂⟩ from Subtype.ext hs, Γ.ev_eq]
  exact Conv.sumsAt_ev_of_eq hw₂ rfl
end GlobalTheory.ArcDeriv
