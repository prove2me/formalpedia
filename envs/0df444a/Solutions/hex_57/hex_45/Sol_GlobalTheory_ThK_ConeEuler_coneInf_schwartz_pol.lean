-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.coneInf_schwartz_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:41:46.34041+00:00
-- url     : https://prove2.me/submissions/41542117-6ade-4933-a389-171df0000745

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_22.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinearStatement
import Definitions.hex_8f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecayStatement
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSchwartzSeminormBoundStatement
import Definitions.hex_bf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationFirstStatement
import Definitions.hex_35.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationSecondStatement
import Definitions.hex_06.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KInfinityPreservesPolynomialDegreeStatement
import Definitions.hex_6b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationThirdStatement
import Definitions.hex_dc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpaceStatement
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationIsoCaseA
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b8.hex_ac.Thm_GlobalTheory_ArchLocalityX_acts_arch_left
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_88.hex_ca.Thm_GlobalTheory_FockKFin_dOp_mem_dStep
import Theorems.hex_ff.hex_70.Thm_GlobalTheory_FockKFin_polLe_mono
import Theorems.hex_bc.hex_98.Thm_GlobalTheory_FockKFin_polLe_succ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_0c.Thm_GlobalTheory_T_config_a_good_model_evaluation_first
import Theorems.hex_ac.hex_2d.Thm_GlobalTheory_T_config_a_good_model_evaluation_third
import Theorems.hex_5b.hex_cc.Thm_GlobalTheory_T_integrable_ideles_power_decay
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_T_integral_schwartz_family_mem_space
import Theorems.hex_97.hex_b8.Thm_GlobalTheory_T_k_infinity_preserves_polynomial_degree
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_T_schwartz_valued_integral_linear
import Theorems.hex_19.hex_ba.Thm_GlobalTheory_T_stronglyMeasurable_iteratedFDeriv_coneInfInt_shiftA
import Theorems.hex_2b.hex_5c.Thm_GlobalTheory_T_triple_schwartz_seminorm_bound
import Theorems.hex_ad.hex_20.Thm_GlobalTheory_ThK_EvAt0_PolEv_pol_eq
import Theorems.hex_4a.hex_58.Thm_GlobalTheory_ThK_coneInfInt_lin
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_ThK_mem_KAt
import Theorems.hex_38.hex_71.Thm_GlobalTheory_ThK_mem_KAt_inf
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
namespace GlobalTheory.ThK.ConeEuler
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ → ∀ (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')), IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
    (ei ≠ 0 ∧ (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) ∧
      ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))), (∀ v, IsNormK K (evFin F v) (μKv v)) →
    ∀ (μEv : ∀ v : Pl F, Measure (idelesAt E (evFin F v))), (∀ v, IsNormE E v (μEv v)) →
    ∀ (μKi : Measure (KAt K (evI F))), IsNormK K (evI F) μKi → ∀ (μEi : Measure (idelesAt E (evI F))), μEi.IsHaarMeasure →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G₁.M.IsGood B.ψ →
    ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')), ∃ g : SInf F (Fin b × Fin (b + a')),
      ⇑g = coneInfFun B G.M om ei K μKi μEi (shiftA H H') X.ν ((b + 2 - a') / 2) f ∧
      (f ∈ G.M.Pol B.ψ B.emb → g ∈ G₁.M.Pol B.ψ B.emb) := by
  intro F E _ _ _ _ _ σ hPr B b a' G G₁ H H' hC e he ei ev hev0 K hK μKv _ μEv _ μKi hμK μEi hμ X om om' hT hG₁ f
  obtain ⟨hei, hev, hpure⟩ := hev0
  obtain ⟨_, _, _, _, _⟩ := idelesAt_facts E (evI F)
  haveI : IsFiniteMeasure μKi := ⟨by rw [hμK.2]; exact ENNReal.one_lt_top⟩
  haveI := hμ
  set z := (b + 2 - a') / 2 with hz
  have hz1 : 1 ≤ z := by
    have := hT.geo.eBig
    omega
  have hk : ∀ k ∈ KAt K (evI F), ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')),
      ∃ f₁ : SInf F (Fin (b + 2) × Fin (b + 2 + a')), Acts (evI F) (om (k, 1)) f f₁ :=
    fun k hk' f => GlobalTheory.ArchLocalityX.acts_arch_left hPr F E σ (b + 2) (b + 2 + a') G.V G.W G.M B.ψ X.β (X.β / X.α) om
      hT.base.cm hT.base.std hT.weil k (mem_KAt.1 hk').2 f
  obtain ⟨N, hN⟩ := GlobalTheory.T.integrable_ideles_power_decay F E σ B hT.base μEi hμ z hz1
  have hbd : ∀ a n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (w : idelesAt E (evI F) → ℝ), Integrable w μEi ∧
      ∀ f (k : KAt K (evI F)) (l : idelesAt E (evI F)),
        SchwartzMap.seminorm ℂ a n (coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1) ≤
          C * w l * (s.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F) ℂ)) f := by
    intro a n
    obtain ⟨s, C₄, h4⟩ := GlobalTheory.T.config_a_good_model_evaluation_first F E σ hPr B b a' G G₁ H H' X om om' hC hT hG₁ e he ei ev hei hev hpure a n N
    obtain ⟨s', C₃, h3⟩ := GlobalTheory.T.triple_schwartz_seminorm_bound F E σ hPr B (b + 2) a' G X om om' hT K hK s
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
  have hmeas : ∀ f (n : ℕ) (y : Fin b × Fin (b + a') → mixedEmbedding.mixedSpace F),
      StronglyMeasurable (Function.uncurry fun (k : KAt K (evI F)) (l : idelesAt E (evI F)) =>
        iteratedFDeriv ℝ n (⇑(coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1)) y) :=
    fun f n y => GlobalTheory.T.stronglyMeasurable_iteratedFDeriv_coneInfInt_shiftA F E σ hPr B b a' G G₁ H H' X om om' hC hT hG₁ e he ei ev hei hev hpure K hK z f n y
  obtain ⟨Tc, hTc⟩ := GlobalTheory.T.schwartz_valued_integral_linear μKi μEi (fun f (k : KAt K (evI F)) (l : idelesAt E (evI F)) =>
      coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1)
    (fun a b' f f' k l => coneInfInt_lin hT.base.std (hk k.1 k.2) a b' f f' l.1) hmeas hbd
  refine ⟨Tc f, hTc f, fun hf => ?_⟩
  have hψ : IsStd B.ψ := hT.base.std
  have hdir : Directed (· ≤ ·) (GlobalTheory.FockKFin.polLe G.M B.emb) := (GlobalTheory.FockKFin.polLe_mono G.M B.emb).directed_le
  have hsub : G.M.Pol B.ψ B.emb ≤ ⨆ m, GlobalTheory.FockKFin.polLe G.M B.emb m := by
    rw [GlobalTheory.ThK.EvAt0.PolEv.pol_eq hψ]
    refine sInf_le ⟨fun g hg => Submodule.mem_iSup_of_mem 0 (Submodule.subset_span hg), fun a b g hg => ?_⟩
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hg
    refine Submodule.mem_iSup_of_mem (m + 1) ?_
    rw [GlobalTheory.FockKFin.polLe_succ]
    exact Submodule.mem_sup_right (GlobalTheory.FockKFin.dOp_mem_dStep _ a b hm)
  obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 (hsub hf)
  obtain ⟨V, hVfin, hVle, hV⟩ := GlobalTheory.T.config_a_good_model_evaluation_third F E σ hPr B b a' G G₁ H H' X om om' hC hT hG₁ e he ei ev hei hev hpure m
  have hmem : ∀ (k : KAt K (evI F)) (l : idelesAt E (evI F)), coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1 ∈ V :=
    fun k l => V.smul_mem _ (hV l.1 l.2 _
      (GlobalTheory.T.k_infinity_preserves_polynomial_degree F E σ hPr B (b + 2) a' G X om om' hT k.1 ((mem_KAt_inf hK).1 k.2) m f hm))
  obtain ⟨s, C, w, hw, hb⟩ := hbd 0 0
  obtain ⟨g', hg'V, hg'⟩ := GlobalTheory.T.integral_schwartz_family_mem_space μKi μEi V hVfin
    (fun (k : KAt K (evI F)) (l : idelesAt E (evI F)) => coneInfInt B G.M om ei (shiftA H H') X.ν z f k.1 l.1) hmem
    (fun y => hmeas f 0 y)
    ⟨C * (s.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F) ℂ)) f, w, hw,
      fun k l => (hb f k l).trans (le_of_eq (by ring))⟩
  have e2 : Tc f = g' := DFunLike.coe_injective ((hTc f).trans hg'.symm)
  rw [e2]
  exact hVle hg'V
end GlobalTheory.ThK.ConeEuler
