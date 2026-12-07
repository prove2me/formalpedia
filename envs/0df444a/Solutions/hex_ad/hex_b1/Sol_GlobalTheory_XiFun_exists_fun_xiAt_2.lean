-- Prove2me | solution 2 for GlobalTheory.XiFun.exists_fun_xiAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:46:57.132285+00:00
-- url     : https://prove2.me/submissions/6ef3b6e4-2cf7-4bc9-ad4d-6ccd3bc4339b

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeEmbeddingLiftDatumHermitianSpace
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LiftDatumAlternatingFormSignEqOne
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Theorems.hex_85.hex_46.Thm_GlobalTheory_XiFun_exists_sec_char_val
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_XiFun_evR_ne_zero_of_pow
import Theorems.hex_f4.hex_02.Thm_GlobalTheory_XiFun_normOne_det
import Theorems.hex_43.hex_9c.Thm_GlobalTheory_XiFun_det_rat
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_XiFun_FO_le_of_pins
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_XiFun_iotaOK_of_latIsom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_IdeleParts_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_Member_PrincLevel_exists_levelK_and_nhds
import Theorems.hex_28.hex_df.Thm_GlobalTheory_Member_exists_ctx
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_Member_exists_iotaOK
import Theorems.hex_04.hex_79.Thm_GlobalTheory_Member_exists_pkgLaws
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.XiFun
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CharRead
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.XiFun
theorem _root_.solution : ∀ (D : D7) (J : CoreJ D), LawsJ J → ∀ j, InR D j → ∀ (p : ℕ) (I : Ideal (𝓞 D.host.E)) (d : DeltaDat (J.Q.Xo j) J.Q.c 0) (xi : (AfE D)ˣ →* ℂˣ), CoverOK d p I → FnAlgClosed d.Xo₂ d.c₂ → XiOK D p xi → ∃ f : Rul d.Xo₂ d.c₂, CoverOK ({ d with cδ := f } : DeltaDat (J.Q.Xo j) J.Q.c 0) p I ∧ RootOK ({ d with cδ := f } : DeltaDat (J.Q.Xo j) J.Q.c 0) ∧ XiAt J j ({ d with cδ := f } : DeltaDat (J.Q.Xo j) J.Q.c 0) xi := by
  intro D J hJ j hj p I d xi hd hcl hxi
  obtain ⟨hp, hI, hlev, hA, hnab⟩ := hd
  have hg := J.toCore.good_σ₀
  have hpin := hJ.pins
  obtain ⟨hr, -, -, -, -, -, -, hemb, hisom, -⟩ := hJ.adPin j hj _ hg
  have hio := iotaOK_of_latIsom J.Q hpin j hj _ (hJ.spaceW j hj _ hg) _ hemb hisom
  have hpq := (exists_iotaOK D J.Q hpin j hj).2
  have hpos : 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q := by omega
  have hσ : d.c₂.F.val.toRingHom = J.σ₀.comp (d.eF.symm : d.c₂.F →+* J.Q.c.F) := RingHom.ext fun _ => rfl
  have hg₂ : GoodEmb d.c₂ (J.σ₀.comp (d.eF.symm : d.c₂.F →+* J.Q.c.F)) := by
    rw [← hσ]; rfl
  obtain ⟨hr', hW⟩ := hJ.modelW j hj _ hg
  have hU := hJ.unf j hj _ hg
  let k₀ := (J.dict j J.σ₀ 1).1
  obtain ⟨C, hC, hCι, hCx⟩ := (exists_ctx D J.Q.H (J.Q.Dw j) d.l₂ d.Xo₂ d.c₂ _ _ D.R.r hr _ hio hpos hA hg₂).2.2
    (J.x₀ j J.σ₀) (fun τ hτ => by
      have h1 := hJ.familyUniformisationBasePointOrthogonal j hj _ hg k₀ τ (((hU.2.1 k₀).2 τ).2 hτ)
      rwa [(hW k₀).1, (hU.2.1 k₀).1] at h1)
  obtain ⟨Kf, hKf⟩ := (PrincLevel.exists_levelK_and_nhds D (J.V j J.σ₀) d.l₂.M).1
  obtain ⟨un, dict, mu, -, -, hP⟩ := exists_pkgLaws D _ _ _ _ _ _ _ _ C hC Kf hKf 1 ⟨continuous_const, fun _ => rfl⟩
    (fun _ => rfl)
  obtain ⟨g, e, F, ik, φ, th, hth, hdu, hdl⟩ := hP.dictLaws
  have hM : d.l₂.M = D.host.g 0 * D.host.g 1 * p := by rw [hlev.2.1, hpin.2.1.1, hp]
  obtain ⟨m, hm, hxm⟩ := hxi.fin
  obtain ⟨f, hf, hfm, hfv, hfx⟩ := exists_sec_char_val D _ _ _ _ _ _ _ _ C.hr (C.unf un) dict C.ι g e F ik φ th C.x₀
    hC.iota hpos hA hg₂ hP.modelW hdl hdu.2.2.2.1 hcl xi
    (fun u _ hu => hxi.tame _ (normOne_det _ u) (by
      rw [← hM]; unfold CongOne; rw [GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers]; exact hu))
    (fun γ hγ => by
      obtain ⟨a, ha⟩ := det_rat _ γ hγ
      exact hxi.rat _ a ha (normOne_det _ γ))
    (fun h => ⟨⟨_, d.hF.symm ▸ FO_le_of_pins J.Q hpin (hxi.val _ (normOne_det _ h))⟩, rfl⟩)
  have hfm' : f ^ m = 1 := hfm m fun h => hxm _ (normOne_det _ h)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, l9⟩ := hlev
  refine ⟨f, ⟨hp, hI, ⟨l1, l2, l3, l4, l5, l6, l7, hf, fun k _ _ _ y => ?_⟩, hA, hnab⟩, ⟨⟨m, hm, hfm'⟩, ?_⟩, ?_⟩
  · exact evR_ne_zero_of_pow _ _ f d.cδ m hm hfm' k y (l9 k y)
  · change ∀ y : FrPt d.Xo₂ d.c₂ (CAt d.c₂.F.val.toRingHom), ∃ a : d.c₂.F,
      evR d.Xo₂ d.c₂ f y = algebraMap d.c₂.F (CAt d.c₂.F.val.toRingHom) a
    rw [hσ]
    exact hfv
  · refine ⟨hr, fun _ => C.unf un, fun _ => dict, 1, ⟨1, one_pos, one_pow 1⟩, fun _ => ⟨hP.unf, hP.modelW,
      g, e, F, ik, φ, th, hth, ?_, fun h γ hmk => ?_⟩⟩
    · rw [← hCι, ← hCx]
      exact hdl
    · rw [one_mul]
      rw [← hCι] at hmk
      exact hfx h γ hmk
end GlobalTheory.XiFun
