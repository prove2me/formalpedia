-- Prove2me | solution 1 for GlobalTheory.CuspScale.isCuspidal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:30.483371+00:00
-- url     : https://prove2.me/submissions/fd1309e3-e4af-4304-854c-c9f13973d3d4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianForm
import Theorems.hex_10.hex_12.Thm_GlobalTheory_CuspScale_ratPts_iff
import Theorems.hex_f4.hex_b3.Thm_GlobalTheory_CuspScale_fd_map
import Theorems.hex_00.hex_53.Thm_GlobalTheory_CuspScale_unipJ_val
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.CuspScale
namespace GlobalTheory.CuspScale
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J₀ J₁ : Matrix (Fin n) (Fin n) E) (k : E), k ≠ 0 → J₁ = k • J₀ →
    ∀ (φ₀ : GAd σ J₀ → ℂ) (φ₁ : GAd σ J₁ → ℂ), (∀ (g : GAd σ J₀) (g' : GAd σ J₁), g.1 = g'.1 → φ₁ g' = φ₀ g) →
      IsCuspidal σ J₀ φ₀ → IsCuspidal σ J₁ φ₁ := by
  intro F E _ _ _ _ _ σ n J₀ J₁ k hk hJ φ₀ φ₁ hφ hc
  subst hJ
  rintro r C ⟨hr, hli, hiso⟩ μ 𝓕 hμ hF g
  have hiso₀ : Formalism.UG.cT (σ : E →+* E) C * J₀ * C = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_eq_zero] at hiso
    exact hiso.resolve_left hk
  let e' := unipJ (σ := σ) J₀ hk C
  have hQ : ∀ u, u ∈ (ratPts σ (k • J₀)).subgroupOf (unipRad σ (k • J₀) C) ↔
      e' u ∈ (ratPts σ J₀).subgroupOf (unipRad σ J₀ C) := by
    intro u
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, unipJ_val]
    exact ratPts_iff J₀ hk (u : GAd σ (k • J₀))
  have hF' := fd_map e'.toMulEquiv e'.continuous.measurable e'.symm.continuous.measurable _ _ hQ μ 𝓕 hF
  have hH : (μ.map e').IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e'
  have h0 := hc r C ⟨hr, hli, hiso₀⟩ (μ.map e') (e' '' 𝓕) hH hF' (toJ J₀ hk g)
  let ψ : unipRad σ (k • J₀) C ≃ᵐ unipRad σ J₀ C := ⟨e'.toEquiv, e'.continuous.measurable, e'.symm.continuous.measurable⟩
  have hψ : MeasurePreserving ψ μ (μ.map e') := ⟨ψ.measurable, rfl⟩
  have himg := hψ.setIntegral_image_emb ψ.measurableEmbedding (fun v => φ₀ ((v : GAd σ J₀) * toJ J₀ hk g)) 𝓕
  rw [← h0]
  refine Eq.trans ?_ himg.symm
  congr 1
  funext u
  refine hφ _ _ ?_
  show ((toJ J₀ hk) (↑u) * (toJ J₀ hk) g).1 = (↑u * g).1
  rw [← map_mul]
  rfl
end GlobalTheory.CuspScale
