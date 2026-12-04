-- Prove2me | solution 1 for GlobalTheory.GBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:29.711693+00:00
-- url     : https://prove2.me/submissions/0630d9e7-9d98-4ba9-a400-2b65b154032a

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_4d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMinOn
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibre
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemMaximalIdeal
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Theorems.hex_0e.hex_f1.Thm_GlobalTheory_GBasis_exists_lin_one
import Theorems.hex_08.hex_48.Thm_GlobalTheory_GBasis_fnR_surj
import Theorems.hex_98.hex_2b.Thm_GlobalTheory_GBasis_eq_of_cmb_one
import Theorems.hex_3c.hex_d5.Thm_GlobalTheory_GBasis_exists_cmb
import Theorems.hex_f2.hex_8f.Thm_GlobalTheory_GBasis_cmb_rel
import Theorems.hex_9f.hex_a4.Thm_GlobalTheory_GBasis_card_eq_of_bases
import Theorems.hex_d9.hex_77.Thm_GlobalTheory_GBasis_val_nonneg
import Theorems.hex_40.hex_60.Thm_GlobalTheory_GBasis_prim_of
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_AdaptedBasis_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_IntegralCombination_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_e7.hex_45.Thm_GlobalTheory_OneBasis_Bridge_exists_bridge
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_f9.hex_84.Thm_GlobalTheory_OneBasis_NormsPf_norms_of_adapted
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.GBasis
namespace GlobalTheory.GBasis
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ (Z : Scheme.{0}) (G₀ : Over Z) [GrpObj G₀] (L₀ : LB G₀.left), L₀.IsLB → ∀ (ρ₀ : LB.Gen (L₀.pull (eSec G₀))), ∀ (χ : Sp V ⟶ Z) (Φ : G.left ⟶ G₀.left) (ω : LB.Iso U.LG.L (L₀.pull Φ)), RigPull G G₀ χ Φ ω U.LG.rig ρ₀ → ∀ (K : Type) [Field K] (x : Sp K ⟶ Z) (gam : K →+* FractionRing V) (h : spMap gam ≫ x = jK V ≫ χ) (θ : LB.Sec (LPow G₀ L₀ ((1 : ℕ) : ℤ) (Over.mk x))), FrameAt G₀ L₀ 1 x gam χ h (fun _ : Fin 1 => θ) → ∀ (k r : ℕ) (τ : Fin r → LB.Sec (LPow G₀ L₀ (k : ℤ) (Over.mk x))), 1 ≤ k → AllBasis G₀ L₀ k x τ → ∃ (φ : A.A.left ⟶ G₀.left) (w : LB.Iso A.L (L₀.pull φ)) (ρ : LB.Gen (A.L.pull (eSec A.A))) (w₀ : W0 U.toUnifPre) (th : SecA A F 1) (ϑ : Fam D.toPre F 1) (cls : Fin r → D.toPre.X) (mu : ℕ) (b τF : Fin r → SecA A F k) (s : Fin r → Fam D.toPre F k) (B : Matrix (Fin r) (Fin r) (FractionRing V)), RigPull A.A G₀ (jK V ≫ χ) φ w ρ ρ₀ ∧ NormW U.toUnifPre w₀ ρ ∧ U.ExpandsF F 1 w₀ th ϑ ∧ Prim D Q v ϑ ∧ Thru w 1 (T' := TFK (R := V) F) (T := Over.mk x) (jFK (R := V) F ≫ spMap gam) θ th ∧ (∀ i, Thru w k (T' := TFK (R := V) F) (T := Over.mk x) (jFK (R := V) F ≫ spMap gam) (τ i) (τF i)) ∧ Adapted k Q cls mu ∧ Norms D Q v k cls s ∧ (∀ i, U.ExpandsF F k w₀ (b i) (s i)) ∧ (∀ t, ∃! a, Cmb τF a t) ∧ (∀ i, Cmb τF (B.map (algebraMap (FractionRing V) F) i) (b i)) ∧ BasisBy G₀ L₀ k x gam χ h τ B := by
  intro hLL h1 h2 h3 h4 V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U Z G₀ _ L₀ hL₀ ρ₀ χ Φ ω hRP K _ x gam h θ
    hFr k r τ hk hτ
  have hB : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨hbij, hlin⟩ := expBijF_and_expandsF_lin hLL V _ hB D A G hG U
  obtain ⟨φ, w, ρ, w₀, hR, hW, hbr⟩ := GlobalTheory.OneBasis.Bridge.exists_bridge Z G₀ L₀ hL₀ ρ₀ V _ D A G U.toUnifPre χ Φ ω hRP
  have cal := GlobalTheory.OneBasis.Calc.main Z G₀ L₀ hL₀ V (jK V ≫ χ) A φ w hR.1 hR.2.1 F
  have lev : ∀ k : ℕ, 1 ≤ k → ∃ (r : ℕ) (cls : Fin r → D.toPre.X) (mu : ℕ)
      (b : Fin r → LB.Sec (LPow G₀ L₀ (k : ℤ) (Over.mk χ))) (bF : Fin r → SecA A F k) (s : Fin r → Fam D.toPre F k),
      BasisAlong G₀ L₀ k (𝟙 _) b ∧
      (∀ i, Thru w k (T' := TFK (R := V) F) (T := Over.mk χ) (jFK (R := V) F ≫ jK V) (b i) (bF i)) ∧
      Adapted k Q cls mu ∧ Norms D Q v k cls s ∧ ∀ i, U.ExpandsF F k w₀ (bF i) (s i) := fun k hk => by
    obtain ⟨r, cls, mu, f, hf, hs⟩ := GlobalTheory.OneBasis.AdaptedFamily.main hLL V ϖ hϖ D Q hQ k hk
    choose s hs using hs F
    obtain ⟨σ, hσ, hσb⟩ := GlobalTheory.OneBasis.ModelBasis.main hLL V D Q A G U k hk r cls mu f hf
    obtain ⟨b, hb, hb'⟩ := hbr k r σ hσb
    choose bF hbF using fun i => ((cal k).1 (Over.mk χ) (jFK (R := V) F ≫ jK V) (Category.assoc _ _ _) (b i)).exists
    exact ⟨r, cls, mu, b, bF, s, hb, hbF, hf.1,
      GlobalTheory.OneBasis.NormsPf.norms_of_adapted hLL h1 h2 h3 h4 V hc ϖ hϖ D Q hQ F v hv k hk r cls mu f s hf hs,
      fun i => hb' i F (f i) (s i) (bF i) (hσ i) (hs i) (hbF i)⟩
  have down : ∀ (k : ℕ) (s : LB.Sec (LPow G₀ L₀ (k : ℤ) (Over.mk (jK V ≫ χ)))), ∃ t : SecA A F k,
      Thru w k (T' := TFK (R := V) F) (T := Over.mk (jK V ≫ χ)) (spMap (algebraMap (FractionRing V) F)) s t :=
    fun k s => ((cal k).1 (Over.mk (jK V ≫ χ)) (jFK (R := V) F) rfl s).exists
  have one : ∀ (k : ℕ) (T : Over Z) (g : Over.mk (jK V ≫ χ) ⟶ T) b s (bF t : SecA A F k),
      Lin G₀ L₀ k g (fun _ : Fin 1 => b) (fun _ => 1) s →
      Thru w k (T' := TFK (R := V) F) (spMap (algebraMap (FractionRing V) F) ≫ g.left) b bF →
      Thru w k (T' := TFK (R := V) F) (T := Over.mk (jK V ≫ χ)) (spMap (algebraMap (FractionRing V) F)) s t →
      t = bF := fun k T g b s bF t a₁ a₂ a₃ => by
    have := (cal k).2.1 (FractionRing V) (jK V ≫ χ) T g (algebraMap (FractionRing V) F) rfl 1 (fun _ => b)
      (fun _ => 1) s (fun _ => bF) t (by simpa only [fnR, map_one] using a₁) (fun _ => a₂) a₃
    simp only [map_one] at this
    exact eq_of_cmb_one this
  have rel : ∀ (k : ℕ), 1 ≤ k → ∀ {n : ℕ} (b : Fin n → SecA A F k) (s : Fin n → Fam D.toPre F k) (a : Fin n → F)
      (t : SecA A F k), (∀ i, U.ExpandsF F k w₀ (b i) (s i)) → Cmb b a t → U.ExpandsF F k w₀ t (∑ i, a i • s i) :=
    fun k hk => cmb_rel (fun t => ((hbij F k hk w₀ hW.1).1 t).exists) (hlin F k w₀)
  have hx : (jFK (R := V) F ≫ spMap gam) ≫ x = jFK (R := V) F ≫ jK V ≫ χ := by rw [Category.assoc, h]

  obtain ⟨th, hth⟩ := ((cal 1).1 (Over.mk x) (jFK (R := V) F ≫ spMap gam) hx θ).exists
  obtain ⟨ϑ, hϑ, hP⟩ : ∃ ϑ, U.ExpandsF F 1 w₀ th ϑ ∧ Prim D Q v ϑ := by
    obtain ⟨r₁, cls₁, mu₁, b₁, bF₁, s₁, hb₁, ht₁, hA₁, hN₁, hE₁⟩ := lev 1 le_rfl
    obtain ⟨b', hb', H⟩ := hFr
    obtain ⟨s₀, l₁, l₂⟩ := H 0
    obtain ⟨t₀, ht₀⟩ := down 1 s₀
    obtain ⟨bF', hbF'⟩ :=
      ((cal 1).1 (Over.mk χ) (jFK (R := V) F ≫ jK V) (Category.assoc _ _ _) (b' 0)).exists
    have e₁ := one 1 _ _ _ _ th t₀ l₁ hth ht₀
    have e₂ := one 1 _ _ _ _ bF' t₀ l₂ hbF' ht₀
    obtain rfl : bF' = th := e₂.symm.trans e₁
    let ga : V →+* F := (algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V))
    have hga : spMap ga = jFK (R := V) F ≫ jK V := Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)
    have cm : ∀ (n : ℕ) (b : Fin n → LB.Sec (LPow G₀ L₀ ((1 : ℕ) : ℤ) (Over.mk χ))) (bF : Fin n → SecA A F 1) s t,
        BasisAlong G₀ L₀ 1 (𝟙 _) b →
        (∀ i, Thru w 1 (T' := TFK (R := V) F) (T := Over.mk χ) (jFK (R := V) F ≫ jK V) (b i) (bF i)) →
        Thru w 1 (T' := TFK (R := V) F) (T := Over.mk χ) (jFK (R := V) F ≫ jK V) s t →
        ∃ c : Fin n → F, (∀ i, 0 ≤ v (c i)) ∧ Cmb bF c t := fun n b bF s t a₁ a₂ a₃ => by
      obtain ⟨c, hc⟩ := (a₁ s).exists
      obtain ⟨c, rfl⟩ := fnR_surj c
      rw [← hga] at a₂ a₃
      refine ⟨fun i => ga (c i), fun i => val_nonneg hϖ hv (c i), (cal 1).2.1 V χ (Over.mk χ) (𝟙 _) ga
        (by rw [hga, Category.assoc]) n b c s bF t hc (fun i => ?_) a₃⟩
      have e : spMap ga ≫ (𝟙 (Over.mk χ) : _ ⟶ _).left = spMap ga := Category.comp_id _
      rw [e]
      exact a₂ i
    obtain ⟨c, hc₀, hc₁⟩ := cm _ b₁ bF₁ _ _ hb₁ ht₁ hbF'
    have hE := rel 1 le_rfl bF₁ s₁ c _ hE₁ hc₁
    choose d hd₀ hd₁ using fun i => cm 1 b' (fun _ => bF') _ _ hb'
      (fun j => by rw [Subsingleton.elim j 0]; exact hbF') (ht₁ i)
    refine ⟨_, hE, prim_of hϖ hQ hA₁ hN₁ (d := fun i => d i 0) hc₀ (fun i => hd₀ i 0) fun i => ?_⟩
    have := rel 1 le_rfl (fun _ : Fin 1 => bF') (fun _ => _) (d i) _ (fun _ => hE) (hd₁ i)
    rw [Fin.sum_univ_one] at this
    exact ((hbij F 1 le_rfl w₀ hW.1).1 _).unique (hE₁ i) this

  obtain ⟨r', cls, mu, b, bF, s, hb, ht, hA, hN, hE⟩ := lev k hk
  choose τF hτF using fun i => ((cal k).1 (Over.mk x) (jFK (R := V) F ≫ spMap gam) hx (τ i)).exists
  have hg : spMap ((algebraMap (FractionRing V) F).comp gam) = jFK (R := V) F ≫ spMap gam :=
    Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)
  have hbas : ∀ t : SecA A F k, ∃! a, Cmb τF a t :=
    (cal k).2.2 K x ((algebraMap (FractionRing V) F).comp gam) (by rw [hg, hx]) r τ τF hτ (by rw [hg]; exact hτF)
  obtain rfl : r' = r := by
    choose s' hs' using fun i => ((hbij F k hk w₀ hW.1).1 (τF i)).exists
    refine card_eq_of_bases hN.1 (s' := s') fun y => ?_
    obtain ⟨t, ht, hu⟩ := (hbij F k hk w₀ hW.1).2 y
    obtain ⟨a, ha, hau⟩ := hbas t
    refine ⟨a, ((hbij F k hk w₀ hW.1).1 t).unique ht (rel k hk τF s' a t hs' ha), fun a' ha' => hau a' ?_⟩
    obtain ⟨t', ht'⟩ := exists_cmb τF a'
    have := rel k hk τF s' a' t' hs' ht'
    rw [← ha'] at this
    rw [← hu t' this]
    exact ht'
  choose g hg using fun i => exists_lin_one G₀ L₀ k
    (Over.homMk (jK V) rfl : Over.mk (jK V ≫ χ) ⟶ Over.mk χ) (b i)
  have hBi : ∀ i, ∃ c : Fin r' → FractionRing V,
      Lin G₀ L₀ k (Over.homMk (spMap gam) h : Over.mk (jK V ≫ χ) ⟶ Over.mk x) τ (fun j => fnR (c j)) (g i) := fun i => by
    obtain ⟨c, hc⟩ := (hτ (FractionRing V) gam (jK V ≫ χ) h (g i)).exists
    obtain ⟨c, rfl⟩ := fnR_surj c
    exact ⟨c, hc⟩
  choose B hBB using hBi
  refine ⟨φ, w, ρ, w₀, th, ϑ, cls, mu, bF, τF, s, Matrix.of B, hR, hW, hϑ, hP, hth, hτF, hA, hN, hE, hbas, fun i => ?_,
    b, hb, fun i => ⟨g i, hBB i, hg i⟩⟩
  obtain ⟨t, ht'⟩ := down k (g i)
  rw [← one k _ _ _ _ (bF i) t (hg i) (ht i) ht']
  exact (cal k).2.1 (FractionRing V) (jK V ≫ χ) (Over.mk x) _ (algebraMap (FractionRing V) F) rfl r' τ (B i) (g i) τF t
    (hBB i) hτF ht'
end GlobalTheory.GBasis
