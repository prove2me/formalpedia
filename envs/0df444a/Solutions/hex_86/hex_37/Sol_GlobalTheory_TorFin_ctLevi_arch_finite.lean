-- Prove2me | solution 1 for GlobalTheory.TorFin.ctLevi_arch_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:01:02.489865+00:00
-- url     : https://prove2.me/submissions/15bfb9bf-7837-4ecd-91d7-e1893a1de9b3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_ff.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolicStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLocalLieRepresentationStatement
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLieStatement
import Definitions.hex_b5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleFiniteQuotientStatement
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariantStatement
import Definitions.hex_3a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRightStatement
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeftStatement
import Definitions.hex_f8.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWordsStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjectionStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariantStatement
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMemStatement
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainIntegralStatement
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimProductTranslatesStatement
import Definitions.hex_d7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPosStatement
import Definitions.hex_f0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementInfinitePointsStatement
import Definitions.hex_87.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBounded
import Theorems.hex_82.hex_24.Thm_GlobalTheory_TorFin_place_finite
import Theorems.hex_87.hex_84.Thm_GlobalTheory_TorFin_prod_embArch
import Theorems.hex_4d.hex_7f.Thm_GlobalTheory_TorFin_levi_mul
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_25.hex_96.Thm_GlobalTheory_AdelicU_commute_embArch
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e3.hex_da.Thm_GlobalTheory_CtLeviCont_isHermND_smul
import Theorems.hex_1c.hex_e1.Thm_GlobalTheory_CtLeviCont_isIsoCols_plane
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d1.hex_7b.Thm_GlobalTheory_T_automorphic_constant_term_parabolic
import Theorems.hex_be.hex_00.Thm_GlobalTheory_T_finite_dim_product_translates
import Theorems.hex_f9.hex_1b.Thm_GlobalTheory_T_levi_element_infinite_points
import Theorems.hex_e8.hex_d1.Thm_GlobalTheory_T_skew_hermitian_norm_adapted_pos
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_T_unipotent_fundamental_domain_integral
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_ThKCtFin_ctLevi_apply
import Theorems.hex_44.hex_26.Thm_GlobalTheory_UAut_isAut_iff_isAutOn
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_UAut_unipFlag_const
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorFin
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
namespace GlobalTheory.TorFin
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0), σ c = -c → ∀ f : UA σ G.W.J → ℂ, (∃ K, IsMaxCpt σ (c • G.W.J.map σ) K ∧ IsAut σ (c • G.W.J.map σ) K (fun x => f ((toGAd hσ G.W.J hc).symm x))) → ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : idelesInf F E => fun a' : idelesInf F E => ctLevi σ G.W W₁ H' μ 𝓕 f h ((a' : (AE F E)ˣ) * a))) := by
  intro _ F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH hσ c hc hcs f hf μ 𝓕 hμ h𝓕 h1 h
  obtain ⟨K, -, hA⟩ := hf
  have hcm := hT.base.cm
  have hJ := GlobalTheory.CtLeviCont.isHermND_smul σ B G.W hT.geo.hW hσ c hc hcs
  have hC := GlobalTheory.CtLeviCont.isIsoCols_plane σ B G.W W₁ H' hH hσ c
  obtain ⟨cc, hcc, -⟩ := existsUnique_isConstTerm hcm hJ hC (isAut_iff_isAutOn.1 hA).left
  have hct := GlobalTheory.T.unipotent_fundamental_domain_integral F E σ B hcm _ _ _ G.W hT.geo.hW hσ c hc hcs d₁ W₁ H' i₀ i₁ hH f μ 𝓕 hμ h𝓕 h1 cc hcc
  have haut := (GlobalTheory.T.automorphic_constant_term_parabolic F E σ hcm _ _ hJ 1 _ (fun _ => 0) hC _ K _ cc inf_le_left (isAut_iff_isAutOn.1 hA)
    (isConstTerm_iff_unipFlag.1 hcc)).1
  have hτ : ∀ w : InfinitePlace F, Nonempty (EmbOver E w) := fun w => inferInstance
  let τ : ∀ w : InfinitePlace F, EmbOver E w := fun w => (hτ w).some
  let T : InfinitePlace F → Set (GAd σ (c • G.W.J.map σ)) := fun w => {a | ∃ (b : GArch σ (c • G.W.J.map σ) w) (z : ℂ), z ≠ 0 ∧
      GlobalTheory.Orb.archMat σ _ (τ w) b = torMat ((c • G.W.J.map σ).map (τ w).1) (fun i => (τ w).1 (H'.x i))
        (fun i => (τ w).1 (c⁻¹ * H'.y i)) z ∧ a = embArch σ _ w b}
  have hfin := GlobalTheory.T.finite_dim_product_translates _ _ T cc
    (by
      rintro i j hij _ ⟨b, -, -, -, rfl⟩ _ ⟨b', -, -, -, rfl⟩
      exact (commute_embArch σ _ b (projArch_embArch_ne σ _ hij b')).eq)
    (fun w => by
      obtain ⟨e1, e2, e3⟩ := GlobalTheory.T.skew_hermitian_norm_adapted_pos F E σ B hcm _ _ _ G.W hT.geo.hW hσ c hc hcs d₁ W₁ H' i₀ i₁ hH (τ w).1
      exact place_finite hcm hJ H'.x (τ w) e1 e2 e3 haut.smooth
        (fun ν hν => haut.left ν (Subgroup.mem_sup_left (by rwa [unipFlag_const]))) haut.zfin)
    _ (Finset.nodup_toList Finset.univ)
  let L : (GAd σ (c • G.W.J.map σ) → ℂ) →ₗ[ℂ] (idelesInf F E → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun a' => toGAd hσ G.W.J hc (leviElt σ G.W W₁ H' a' * h)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ {f : GAd σ (c • G.W.J.map σ) → ℂ |
    ∃ a : InfinitePlace F → GAd σ (c • G.W.J.map σ), (∀ i, a i ∈ T i) ∧
      f = fun g => cc ((Finset.univ.toList.map a).prod * g)}).map L) (Submodule.span_le.2 ?_)
  rintro _ ⟨t, rfl⟩
  obtain ⟨hi, hz⟩ := GlobalTheory.T.levi_element_infinite_points F E σ B hcm _ _ _ G.W hT.geo.hW hσ c hc hcs d₁ W₁ H' i₀ i₁ hH t.1 t.2
  refine ⟨_, Submodule.subset_span ⟨fun w => embArch σ _ w (projArch σ _ w (toGAd hσ G.W.J hc (leviElt σ G.W W₁ H' t))),
    fun w => ?_, rfl⟩, funext fun t' => ?_⟩
  · obtain ⟨z, hz0, e⟩ := hz w (τ w)
    exact ⟨_, z, hz0, e, rfl⟩
  · rw [prod_embArch hi]
    change cc (_ * toGAd hσ G.W.J hc (leviElt σ G.W W₁ H' t' * h)) = ctLevi σ G.W W₁ H' μ 𝓕 f h (t'.1 * t.1)
    rw [ctLevi_apply, hct, mul_comm t'.1, levi_mul hT hH, mul_assoc, map_mul (toGAd hσ G.W.J hc) (leviElt σ G.W W₁ H' t)]
end GlobalTheory.TorFin
