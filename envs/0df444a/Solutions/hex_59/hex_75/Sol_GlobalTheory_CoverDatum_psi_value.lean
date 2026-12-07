-- Prove2me | solution 1 for GlobalTheory.CoverDatum.psi_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:29.624643+00:00
-- url     : https://prove2.me/submissions/f410f75d-740e-4a2a-8e11-7abf61b6e1bf

import Mathlib
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Theorems.hex_c3.hex_4f.Thm_GlobalTheory_CoverDatum_value_ratio_complex
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_78.hex_cb.Thm_GlobalTheory_LevelActionLaws_exists_levAut
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8c.hex_72.Thm_GlobalTheory_Member_AALev_gLat_one
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_70.hex_78.Thm_GlobalTheory_ShortMove_rdU_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_5a.hex_b0.Thm_GlobalTheory_TwistTie_gLat_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
open GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter GlobalTheory.PinnedClassSum Formalism.L2.Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CoverDatum
theorem _root_.solution (V : HSp D) {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n r : ℕ}
    (d : DeltaDat Xo c n) (hr : V.rank = r) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (hι : GlobalTheory.Member.IotaOK Dw V io) (hpq : 1 ≤ Dw.p + Dw.q) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (hx₀ : ∀ τ : D.host.E →+* ℂ, τ (H.rt : D.host.E) = H.rt0 →
      ReciprocityTheory.ChartRestriction.G.FD.gram τ (-(Matrix.reindex (finCongr hr) (finCongr hr) V.gram).transpose) (x₀ τ) =
        Matrix.diagonal fun a : Fin r => ((ReciprocityTheory.ChartRestriction.G.FD.sgn Dw.q (a : ℕ) : ℝ) : ℂ))
    (hd : d.IsLev) (hA₂ : d.l₂.A = 1) (xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ) (N : ℕ) (hN : 0 < N)
    (hxN : ∀ h : GA D V, xi (Matrix.GeneralLinearGroup.det (finHom V h)) ^ N = 1)
    (hrat : ∀ γ ∈ GQ V, xi (Matrix.GeneralLinearGroup.det (finHom V γ)) = 1) (U₂ : _) (dict₂ : _) (c0 : ℂ) (hc0 : c0 ^ N = 1)
    (hv : GlobalTheory.OneMapAll.CXiAt V hr c.F.val.toRingHom d U₂ dict₂ io x₀ xi c0)
    (ψ : (LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) →* c.Fˣ) (hψ : d.PsiTie ψ)
    (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) (s : Sim Dw) (hs : s.InGam l d.l₂)
    (hk : ∀ a, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = k (Submodule.Quotient.mk a))
    (u : GA D V) (hu : L2.Pj.gLat V u = latHat V)
    (hlift : ∀ a, ∃ w ∈ latGHat V 1,
      (finHom V u).1.mulVec (finVec V (io a)) = finVec V (io (s.f d.l₂.M a)) + d.l₂.M • w) :
    (((ψ k : c.Fˣ) : c.F) : ℂ) = (xi (Matrix.GeneralLinearGroup.det (finHom V u)) : ℂˣ) := by
  subst hr
  obtain ⟨hU, hW, g₀, e₀, F, ik, φ, th, hth, hD, hval⟩ := hv
  obtain ⟨-, -, -, -, -, -, -, hsec, hne⟩ := hd
  have hc0' : c0 ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hc0; exact zero_ne_one hc0
  obtain ⟨γ, hγ, hΛ, hm, -⟩ := hD.2 1
  have hv := hval 1 γ ⟨hγ, hΛ, hm⟩
  obtain ⟨hx, -⟩ := GlobalTheory.ShortMove.rdU_eq U₂ d.cδ _ _ (hv ▸ mul_ne_zero hc0' (Units.ne_zero _))
  let z := U₂.un _ ⟨_, hx⟩
  obtain ⟨ρ, hρ⟩ := GlobalTheory.LevelActionLaws.exists_levAut hpq d.Xo₂ s hs.1
  obtain ⟨hρs, ν, -⟩ := id hρ
  obtain ⟨z', hz'⟩ := (GlobalTheory.exists_unique_frMove _ H Dw d.l₂ d.Xo₂ d.c₂ ρ.hom ν hρs _ z).1
  have h1 := value_ratio_complex V U₂ dict₂ io e₀ F ik φ th x₀ (RingHom.ext fun _ => rfl) hA₂ hpq hU hW hD hι hth
    (fun k τ hτ => by
      rw [(hW k).1, (hU.2.1 k).1]
      exact hx₀ τ (((hU.2.1 k).2 τ).1 hτ)) d.cδ hsec c0 xi N hN hc0 hxN hval hrat s ρ hρ u
    (by unfold latGHat; rw [hu, GlobalTheory.TwistTie.gLat_one]) (fun b _ => hlift b) z z' hz'.1
  have h2 : toC (evR d.Xo₂ d.c₂ d.cδ z') = (((ψ k : c.Fˣ) : c.F) : ℂ) * toC (evR d.Xo₂ d.c₂ d.cδ z) ∧
      toC (evR d.Xo₂ d.c₂ d.cδ z) ≠ 0 := by
    letI : Field (CAt (c.F.val.toRingHom.comp (d.eF.symm : d.c₂.F →+* c.F))) := inferInstanceAs (Field ℂ)
    haveI : IsAlgClosed (CAt (c.F.val.toRingHom.comp (d.eF.symm : d.c₂.F →+* c.F))) := inferInstanceAs (IsAlgClosed ℂ)
    exact ⟨hψ k s ρ hs (fun a => ⟨s.f d.l₂.A a - a, by rw [hA₂, one_smul]⟩) hρ hk _ z z' hz'.1, hne _ z⟩
  exact mul_right_cancel₀ h2.2 (h2.1.symm.trans h1)
end GlobalTheory.CoverDatum
