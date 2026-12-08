-- Prove2me | solution 1 for GlobalTheory.ThK.exists_clm_coneInfFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:05:36.357432+00:00
-- url     : https://prove2.me/submissions/56fcbf0d-c7ac-497c-912d-bbf8aa62b2dc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsInf
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_e7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATriplesCompatibilityStatement
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_35.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationSecondStatement
import Definitions.hex_63.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAFourth
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2f.hex_19.Thm_GlobalTheory_ArchIdeleDecay_integrable_absE_pow_div
import Theorems.hex_5c.hex_1b.Thm_GlobalTheory_ArchKX_locOpInf_unif_bound
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_8c.Thm_GlobalTheory_ParamSchwartz_iteratedIntegral_clm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e7.hex_43.Thm_GlobalTheory_T_config_a_triples_compatibility
import Theorems.hex_19.hex_ba.Thm_GlobalTheory_T_stronglyMeasurable_iteratedFDeriv_coneInfInt_shiftA
import Theorems.hex_9e.hex_b6.Thm_GlobalTheory_ThK_ArchActs_acts_inf
import Theorems.hex_4a.hex_58.Thm_GlobalTheory_ThK_coneInfInt_lin
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_ThK_mem_KAt
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
      ei ≠ 0 → (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) →
      (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))),
      IsNormK K (evI F) μK → μ.IsHaarMeasure →
    ∃ T : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')), ∀ f, ⇑(T f) = coneInfFun B G.M om ei K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) f := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' X om om' om₁ om₁' hC hT hT₁ e he ei ev hei hev hpure K hK μK μ hμK hμ
  obtain ⟨_, _, _, _, _⟩ := idelesAt_facts E (evI F)
  haveI : IsFiniteMeasure μK := ⟨by rw [hμK.2]; exact ENNReal.one_lt_top⟩
  haveI := hμ
  set z := (b + 2 - a') / 2 with hz
  have hz1 : 1 ≤ z := by
    have := hT.geo.eBig
    omega
  have hk : ∀ k ∈ KAt K (evI F), ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')),
      ∃ f₁ : SInf F (Fin (b + 2) × Fin (b + 2 + a')), Acts (evI F) (om (k, 1)) f f₁ :=
    fun k hk' f => GlobalTheory.ThK.ArchActs.acts_inf hKP F E σ B (b + 2) a' G X om om' hT k (mem_KAt.1 hk').2 f
  obtain ⟨N, hN⟩ := GlobalTheory.ArchIdeleDecay.integrable_absE_pow_div F E σ B hT.base μ hμ z hz1
  refine GlobalTheory.ParamSchwartz.iteratedIntegral_clm μK μ (fun f k l => coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1) ?_ ?_ ?_
  · intro a b' f f' k l
    exact coneInfInt_lin hT.base.std (hk k.1 k.2) a b' f f' l.1
  · intro f n y
    exact GlobalTheory.T.stronglyMeasurable_iteratedFDeriv_coneInfInt_shiftA F E σ hKP.base B b a' G G₁ H H' X om om' hC hT hT₁.geo.hM e he ei ev hei hev hpure K hK z f n y
  · intro a n
    obtain ⟨s, C₄, h4⟩ := GlobalTheory.T.config_a_triples_compatibility hKP F E σ B b a' G G₁ H H' X om om' om₁ om₁' hC hT hT₁ e he ei ev hei hev hpure a n N
    obtain ⟨s', C₃, h3⟩ := GlobalTheory.ArchKX.locOpInf_unif_bound hKP F E σ B (b + 2) a' G X om om' hT K hK s
    refine ⟨s', max C₄ 0 * max C₃ 0, _, hN, fun f k l => ?_⟩
    set q := s.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F) ℂ)
    set q' := s'.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F) ℂ)
    set P : ℝ := (1 + ∑ w, ‖piInf (B.emb w) (l.1 : AE F E)‖) ^ N with hP
    have hP0 : 0 < P := pow_pos (by positivity) _
    have hA : 0 ≤ (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z := by positivity
    have e1 : coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1 =
        ((X.ν l.1 : ℂ) * ((GlobalTheory.Doubling.absE F E l.1 : ℝ) : ℂ) ^ z) •
          ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l.1))) (locOpInf (om (k.1, 1)) f)) := rfl
    have hn : ‖(X.ν l.1 : ℂ) * ((GlobalTheory.Doubling.absE F E l.1 : ℝ) : ℂ) ^ z‖ = (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z := by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4' := h4 (locOpInf (om (k.1, 1)) f) l.1 l.2
    have h3' := h3 k.1 k.2 f
    have hq0 : 0 ≤ q (locOpInf (om (k.1, 1)) f) := apply_nonneg _ _
    have hq0' : 0 ≤ q' f := apply_nonneg _ _
    set Y := SchwartzMap.seminorm ℂ a n (ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l.1))) (locOpInf (om (k.1, 1)) f)))
    have hY0 : 0 ≤ Y := apply_nonneg _ _
    have hY : Y ≤ max C₄ 0 * (max C₃ 0 * q' f) / P := by
      rw [le_div_iff₀ hP0, mul_comm]
      calc P * Y ≤ C₄ * q (locOpInf (om (k.1, 1)) f) := h4'
        _ ≤ max C₄ 0 * q (locOpInf (om (k.1, 1)) f) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq0
        _ ≤ max C₄ 0 * (max C₃ 0 * q' f) := by
          refine mul_le_mul_of_nonneg_left (h3'.trans ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq0'
    rw [e1, map_smul_eq_mul, hn]
    calc (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z * Y ≤ (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z * (max C₄ 0 * (max C₃ 0 * q' f) / P) :=
          mul_le_mul_of_nonneg_left hY hA
      _ = max C₄ 0 * max C₃ 0 * ((GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z / P) * q' f := by
          field_simp
end GlobalTheory.ThK
