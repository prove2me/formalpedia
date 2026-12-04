-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.exists_arcIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:11:26.573729+00:00
-- url     : https://prove2.me/submissions/6c39afc3-b8a1-4661-bdc3-766f2c78624a

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_ArcOfModel_evPt_eq
import Theorems.hex_f3.hex_59.Thm_GlobalTheory_ArcOfModel_qkExt_fracPt
import Theorems.hex_03.hex_c4.Thm_GlobalTheory_ArcOfModel_exists_tateIsoQ
import Theorems.hex_fc.hex_29.Thm_GlobalTheory_ArcOfModel_exists_tateIsoQ_ext
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_AnPairing_tauBimult
import Theorems.hex_37.hex_aa.Thm_GlobalTheory_ArcOfModel_nonempty_secFn
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_ArcOfModel_psiEven
import Theorems.hex_97.hex_f5.Thm_GlobalTheory_ArcOfModel_psiUnitOn
import Theorems.hex_a4.hex_c3.Thm_GlobalTheory_ArcOfModel_psi_weight_zero_linear_combination
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_aa.Thm_GlobalTheory_DetExtend_exists_factor
import Theorems.hex_2c.hex_db.Thm_GlobalTheory_DetExtend_lieMult_extend
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_0d.hex_29.Thm_GlobalTheory_GtDict_qk_equiv_iff
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_ToricData_psiUnitOn
import Theorems.hex_9a.hex_9e.Thm_GlobalTheory_ToricData_psi_weight_zero_linear_combination
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
namespace GlobalTheory.ArcOfModel
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    (D : Datum H) (l : Geo.Tor.Level H) {c : Coeff l} {O : Type} [CommRing O] (β : O →+* c.F) (b : O →+* ℂ)
    (P : PolAV (Sp ℂ)) (rig : LB.Gen (P.L.pull (eSec P.A))) (rig_gen : rig.IsGen)
    (cub : CubicalStr P.A ⟨P.L, rig, P.isLB, rig_gen⟩)
    (sym : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(ι[P.A]).left, 𝟙 P.A.left] ![1, -1])) (sym_gen : sym.IsGen)
    (sym_rig : LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ sym (eSec P.A)) (LB.oneGen P.L)) :
    letI := H.starRing
    ∀ (oa : P.OAct (𝓞 E)),
      (∃ w : LB.Gen (LB.LinComb P.L (K := Fin 4)
          ![(padd P.A (𝟙 _) (oa.act H.w0)).left, 𝟙 P.A.left, (oa.act H.w0).left, (toUnit P.A ≫ η[P.A]).left]
          ![1, -2, -1, 2]),
        w.IsGen ∧ LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ w (eSec P.A)) (LB.oneGen P.L)) →
    ∀ (A : AnArc (𝓞 E)) (u : HolUnif P.A P.L A.gB) (lam : u.Λ = A.abelian₂),
      u.IsAH A.Hm (fun m => A.chi ⟨m, lam.le m.2⟩) → u.IsRig rig →
      (∀ j : ℕ, 1 ≤ j → ∀ θ, u.IsThetaFn A.Hm (fun m => A.chi ⟨m, lam.le m.2⟩) j θ → ∃ s, u.IsFnPow j s θ) →
      (∀ (x : 𝓞 E) z, u.ex (A.F x z) = u.ex z ≫ oa.act x) →
      (∀ y, (A.psi y : ℂ) = eTwoPi (A.T y (H.w0 • y))) → Nontrivial A.X → (∀ y y', (2 * l.M' : ℤ) ∣ A.be y y') →
    ∀ (D' : Datum H) (gam : D'.La ≃ₗ[𝓞 E] A.La), (∀ v v', A.EF (gam v) (gam v') = D'.EF v v') →
    ∀ (t : D.La → D'.La) (f : ℕ → D.La →ₗ[𝓞 E] D'.La) (ν : ℕ → ℤ),
      (∀ n m : ℕ, 0 < n → 0 < m → ∀ v, ∃ e, f (n * m) v = f n v + n • e) →
      (∀ n : ℕ, 0 < n → ∀ v, (∃ e, f n v = n • e) → ∃ e, v = n • e) →
      (∀ n : ℕ, 0 < n → ∀ v', ∃ v e, v' = f n v + n • e) →
      (∀ n : ℕ, 0 < n → ∀ v v', (n : ℤ) ∣ D'.EF (f n v) (f n v') - ν n * D.EF v v') →
      (∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ e, f l.M v = t v + l.M • e) →
      (∀ v, ∃ e, f l.A v = t v + l.A • e) →
      (∀ z : O, ((β z : c.F) : ℂ) = zeta l.A → b z = Complex.exp (-(2 * Real.pi * Complex.I) * (ν l.A : ℂ) / l.A)) →
      (∀ r : O, ((β r : c.F) : ℂ) = H.rt0 → ∀ τ : 𝓞 E →+* ℂ, ∃ n, LieMult (ofRingAct oa.toRingAct) (𝟙 (Sp ℂ)) τ n ∧
        n + Module.finrank (𝓞 E) A.X = if τ H.rt = b r then D.p else D.q) →
    ∃ (a : ArcIn D l β ℂ b) (Λ : GtAn a) (hA : Λ.A = A),
      a.D₀.P = P ∧ HEq a.D₀.rig rig ∧ HEq a.D₀.cub cub ∧ HEq a.D₀.sym sym ∧ HEq a.oa.onB oa ∧ HEq Λ.u u ∧
      (∀ v, QkExt (algebraMap _ ℂ) (a.eta v) (Λ.toGtDict.qk l.M (cast (congrArg AnArc.La hA.symm) (gam (t v))))) ∧
      ∀ v, QkExt (algebraMap _ ℂ) (a.etaA v) (Λ.toGtDict.qk l.A (cast (congrArg AnArc.La hA.symm) (gam (t v)))) := by
  let _ := H.starRing
  intro oa ⟨w, hw, hw₀⟩ A u lam ah hrig hθ hact hT hX hbe D' gam hgam t f ν tow inj sur mul levM levA hζ hLie
  let D₀ := degPre A P rig rig_gen cub sym sym_gen sym_rig u
  let d := dict A P rig rig_gen cub sym sym_gen sym_rig u lam ah hrig oa hact
  have hψ := degPre_psi A P rig rig_gen cub sym sym_gen sym_rig u
  have he : D₀.PsiEven := psiEven (D := D₀) (ε := LinearEquiv.refl _ A.X) lam ah (fun _ => rfl) hψ
  obtain ⟨I, hIζ, hI⟩ := exists_tateIsoQ (D := D) d hX (fun n => gam.toLinearMap ∘ₗ f n) ν
    (fun n m hn hm v => (tow n m hn hm v).elim fun e h =>
      ⟨gam e, (congrArg gam h).trans (by rw [map_add, map_nsmul]; rfl)⟩)
    (fun n hn v ⟨e, h⟩ => inj n hn v ⟨gam.symm e, gam.injective (h.trans
      ((map_nsmul gam _ _).trans (congrArg (n • ·) (gam.apply_symm_apply e))).symm)⟩)
    (fun n hn v' => by
      obtain ⟨v, e, h⟩ := sur n hn (gam.symm v')
      exact ⟨v, gam e, (gam.apply_symm_apply v').symm.trans ((congrArg gam h).trans (by rw [map_add, map_nsmul]; rfl))⟩)
    (fun n hn v v' => hgam _ _ ▸ mul n hn v v')
  have lev : ∀ (k : ℕ) [NeZero k] (v : D.La), (∃ e, f k v = t v + k • e) →
      QkPt.Equiv D₀ ℂ (d.qk k (gam (t v))) (I.ev k v) := fun k _ v ⟨e, h⟩ => by
    rw [hI, evPt_eq]
    exact (d.qk_equiv_iff _ _ _).2 ⟨gam e, (congrArg gam h).trans (by rw [map_add, map_nsmul]; rfl)⟩
  let a : ArcIn D l β ℂ b :=
    { D₀ := D₀
      oa := oAct A P rig rig_gen cub sym sym_gen sym_rig u lam ah hrig oa hact
      nontriv := hX
      even := he
      bimult := AnPairing.tauBimult d
      gen := psiUnitOn (D := D₀) (ε := LinearEquiv.refl _ A.X) (fun _ => rfl) hψ
      w0 := psi_weight_zero_linear_combination (D := D₀) (ε := LinearEquiv.refl _ A.X) lam ah hrig (fun _ => rfl) hψ _
        (show H.w0 + H.bar H.w0 = 1 by rw [HostModel.cmHost_bar_halfIntegerGenerator, add_sub_cancel]) (hact _) hT w hw hw₀
      be := A.be
      be_symm := A.be_symm
      be_pos := A.be_pos
      be_adj := A.be_adj
      be_dvd := hbe
      eta := fun v => fracPt d l.M (gam (t v))
      etaA := fun v => fracPt d l.A (gam (t v))
      geom := fun F _ _ _ r z hr hz g hg => by
        obtain ⟨I', hζ', hI'⟩ := exists_tateIsoQ_ext d hL hL₂ he I F
        refine ⟨fun σ => ?_, I', ?_, fun v => hI' _ v _ (lev _ v (levA v)), fun v hv => hI' _ v _ (lev _ v (levM v hv))⟩
        · obtain ⟨τ, rfl⟩ := DetExtend.exists_factor g σ
          obtain ⟨n, h₁, h₂⟩ := hLie r hr τ
          have := P.isAb.smooth
          refine ⟨n, ?_, h₂.trans ?_⟩
          · have := (DetExtend.lieMult_extend g _ _ τ n).2 h₁
            rwa [Category.comp_id] at this
          · simp only [RingHom.comp_apply, g.injective.eq_iff]
        · rw [hζ', hIζ, hζ z hz, hg]; rfl }
  obtain ⟨σ⟩ := nonempty_secFn d hθ
  exact ⟨a, ⟨⟨d, fun _ _ => rfl⟩, σ⟩, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    fun v => qkExt_fracPt d _ _, fun v => qkExt_fracPt d _ _⟩
end GlobalTheory.ArcOfModel
