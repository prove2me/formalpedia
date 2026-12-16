-- Prove2me | solution 1 for GlobalTheory.LagrUniq.exists_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:32.830326+00:00
-- url     : https://prove2.me/submissions/139dd9c5-3a10-4362-89b6-f13c1c775506

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_79.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitiveStatement
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitianStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneFactor
import Theorems.hex_d4.hex_f9.Thm_GlobalTheory_LagrUniq_smul_of_commute
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_LagrUniq_incM_one
import Theorems.hex_8f.hex_6e.Thm_GlobalTheory_LagrUniq_exists_model
import Theorems.hex_b2.hex_10.Thm_GlobalTheory_LagrUniq_ne_zero_of_surjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_LowestKTypeDetermines_exists_model
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_exists_model
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f3.hex_09.Thm_GlobalTheory_SnMass_Inhab_exists_model
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_62.hex_e2.Thm_GlobalTheory_T_eigen_intertwiner_good_models
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_T_eigen_intertwiner_transitive
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LagrUniq
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.LagrUniq
theorem _root_.solution {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {r s r' s' : ℕ}
    (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (hM : M.IsGood B.ψ)
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d))
    (hco : ∀ x : Matrix (Fin n) (Fin d) E, ∃ y z : Fin n × Fin d → F,
      co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) :
    ∃ T : Fn F n d →ₗ[ℂ] Fn F n d, (∀ Φ ∈ schA F (Fin n × Fin d), T Φ ∈ schA F (Fin n × Fin d)) ∧
      (∀ Ψ ∈ schA F (Fin n × Fin d), ∃ Φ ∈ schA F (Fin n × Fin d), T Φ = Ψ) ∧
      (∀ u, ∀ Φ ∈ schA F (Fin n × Fin d), T (co.rho B.ψ u Φ) = M.co.rho B.ψ u (T Φ)) ∧
      ∀ l ∈ (adeleClass F).adm (Fin n × Fin d), l ∘ₗ T ∈ (adeleClass F).adm (Fin n × Fin d) := by
  obtain ⟨vac, T₀, ei₀, ev₀, g₀, s₀, m₀, i₀, v₀, p₀⟩ := exists_model hB hX hW hM co hco
  obtain ⟨vac', T, ei, ev, g, s, m, i, v₁, p⟩ := exists_model hB hX hW g₀ M.co hM.rat
  have hT : IsEv B (⟨co, vac, M.μ, M.dom⟩ : Model σ X W) (⟨M.co, vac', M.μ, M.dom⟩ : Model σ X W) 1 1 ∅ T :=
    ⟨m, fun z Φ hΦ => by
      rw [incM_one, incM_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; exact i z Φ hΦ,
      fun u hu => hu.elim, ei, ev, ne_zero_of_surjective s, v₁, p⟩
  have hTT : IsEv B M (⟨M.co, vac', M.μ, M.dom⟩ : Model σ X W) 1 1 ∅ (T ∘ₗ T₀) := by
    refine ⟨fun Φ hΦ => m _ (m₀ Φ hΦ), fun z Φ hΦ => ?_, fun u hu => hu.elim, ei.comp ei₀, fun v => ev v ∘ₗ ev₀ v,
      ne_zero_of_surjective (s.comp s₀), fun v => ⟨?_, ?_⟩, fun f φ hφ hφv => ?_⟩
    · rw [incM_one, incM_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, LinearMap.comp_apply, i₀ z Φ hΦ]
      exact i z _ (m₀ Φ hΦ)
    · rw [LinearMap.comp_apply, (v₀ v).1]; exact (v₁ v).1
    · rw [Submodule.map_comp, (v₀ v).2, (v₁ v).2]
    · rw [LinearMap.comp_apply, p₀ f φ hφ hφv]
      refine p _ _ (fun v => ?_) ?_
      · rw [← (v₀ v).2]; exact Submodule.mem_map_of_mem (hφ v)
      · filter_upwards [hφv] with v hv
        rw [hv]; exact (v₀ v).1
  obtain ⟨c, hc⟩ := smul_of_commute B.ψ hB.std (T ∘ₗ T₀)
    (GlobalTheory.T.eigen_intertwiner_good_models F E σ B n d n d X W X W _ _ 1 1 ∅ _ hM g hTT) (fun w φ hφ => by
      obtain ⟨u, rfl⟩ := M.co.e.surjective w
      show T (T₀ (M.co.rho B.ψ u φ)) = M.co.rho B.ψ u (T (T₀ φ))
      rw [i₀ u φ hφ]
      exact i u _ (m₀ φ hφ))
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨Φ, hΦ, h0⟩ := GlobalTheory.T.eigen_intertwiner_transitive F E σ B n d n d X W X W _ _ 1 1 ∅ _ hM g hTT
    exact h0 (by rw [hc Φ hΦ, zero_smul])
  refine ⟨T, m, fun Ψ hΨ => ⟨c⁻¹ • T₀ Ψ, Submodule.smul_mem _ _ (m₀ Ψ hΨ), ?_⟩, i,
    GlobalTheory.T.eigen_intertwiner_good_models F E σ B n d n d X W X W _ _ 1 1 ∅ _ g₀ g hT⟩
  rw [map_smul, show T (T₀ Ψ) = c • Ψ from hc Ψ hΨ, smul_smul, inv_mul_cancel₀ hc0, one_smul]
end GlobalTheory.LagrUniq
