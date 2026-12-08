-- Prove2me | solution 1 for GlobalTheory.ConeArchDecay.decay_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:31:33.273731+00:00
-- url     : https://prove2.me/submissions/e3659ef6-ad4f-4efc-923a-69d04abf8cd2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_ae.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAFourth
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_5a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeAArchimedeanSecond
import Theorems.hex_de.hex_e5.Thm_GlobalTheory_ConeArchDecay_exists_one_add_le
import Theorems.hex_7e.hex_6d.Thm_GlobalTheory_ConeArchDecay_arch_slice_decay
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b8.hex_ac.Thm_GlobalTheory_ArchLocalityX_acts_arch_left
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_fa.Thm_GlobalTheory_EvZeroInf_exists_finPart_ne_zero
import Theorems.hex_ef.hex_d6.Thm_GlobalTheory_EvZeroInf_finPart_add
import Theorems.hex_6d.hex_b7.Thm_GlobalTheory_EvZeroInf_pure_eq_tens
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_12.Thm_GlobalTheory_StabHaar_stabEx
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_ThK_locOpInf_rho
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_ThK_mem_KAt
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeArchDecay
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ → ∀ (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')), IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
    (ei ≠ 0 ∧ (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) ∧
      ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G₁.M.IsGood B.ψ →
    ∀ (f : SInf F (Fin (b + 2) × Fin (b + 2 + a'))) (y : Fin b × Fin (b + a') → mixedEmbedding.mixedSpace F),
      ∀ N : ℕ, ∃ C : ℝ, ∀ k ∈ KAt K (evI F), ∀ l ∈ idelesAt E (evI F),
        ‖ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l))) (locOpInf (om (k, 1)) f)) y‖ ≤
          C / (1 + ∑ w, ‖piInf (B.emb w) (l : AE F E)‖) ^ N := by
  intro F E _ _ _ _ _ σ hP B b a' G G₁ H H' hC e he ei ev hloc K hK X om om' hT hG₁ f y N
  obtain ⟨-, hev, hpure⟩ := hloc
  have hKc : IsCompact (K : Set (UA σ G.V.J)) := by
    obtain ⟨K', _, _, hK', hc, -, -⟩ := GlobalTheory.StabHaar.stabEx hP F E σ B _ G.V _ _ hT.base hT.geo.hV
    have hKK : K = K' := by
      ext g
      rw [hK g, hK' g]
    subst hKK
    exact hc
  have hM := hT.geo.hM
  have hSB : ∀ v, G.M.vac v ∈ SB _ := fun v => (hM.vac v).1
  have hΦ : pure f G.M.vac ∈ schA F _ := GlobalTheory.TensUniq.pure_mem_schA f _ hSB hM.std
  have hrest : ∀ h : SInf F (Fin (b + 2) × Fin (b + 2 + a')), Rest (evI F) (⇑h) (GlobalTheory.EvZeroInf.finPart G.M.vac) :=
    fun h => ⟨fun x z hz => GlobalTheory.EvZeroInf.finPart_add _ x z hz, GlobalTheory.TensUniq.pure_mem_schA h _ hSB hM.std⟩
  obtain ⟨x₀, hx₀⟩ := GlobalTheory.EvZeroInf.exists_finPart_ne_zero G₁.M.vac (fun v => (hG₁.vac v).2.1) hG₁.std
  obtain ⟨D, hD⟩ := arch_slice_decay hC he hT hΦ (isCompact_KAt hKc (evI F)) x₀ N
  set c : ℂ := GlobalTheory.EvZeroInf.finPart G₁.M.vac (fun i => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y i), x₀ i)) with hc
  have hc0 : c ≠ 0 := hx₀ _ fun i => rfl
  have key : ∀ k ∈ KAt K (evI F), ∀ l : (AE F E)ˣ,
      e (G.M.co.rho B.ψ (partInf F (shiftA H H' l)) (om (k, 1) (pure f G.M.vac)))
          (fun q => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y q), x₀ q)) =
        ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l))) (locOpInf (om (k, 1)) f)) y * c := by
    intro k hk l
    have hA1 := acts_locOpInf (GlobalTheory.ArchLocalityX.acts_arch_left hP F E σ _ _ G.V G.W G.M B.ψ X.β (X.β / X.α) om
      hT.base.cm hT.base.std hT.weil k (mem_KAt.1 hk).2 f) _ (hrest f)
    have hA2 := (locOpInf_rho G.M.co hT.base.std (shiftA H H' l) (locOpInf (om (k, 1)) f)).1 _ (hrest _)
    have h3 := hpure (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l))) (locOpInf (om (k, 1)) f)) G.M.vac hSB
      (Eventually.of_forall fun _ => rfl)
    have h4 : (fun v => ev v (G.M.vac v)) = G₁.M.vac := funext fun v => (hev v).1
    rw [h4] at h3
    rw [GlobalTheory.EvZeroInf.pure_eq_tens, hA1, hA2, ← GlobalTheory.EvZeroInf.pure_eq_tens, h3, GlobalTheory.EvZeroInf.pure_eq_tens]
    show ei _ (fun i => evI F _) * GlobalTheory.EvZeroInf.finPart G₁.M.vac _ = _
    congr 2
    funext i
    exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply _
  obtain ⟨Mb, hMb0, hMb⟩ := exists_one_add_le (F := F) (E := E) B
  refine ⟨‖c‖⁻¹ * |D| * (1 + Mb) ^ N, fun k hk l _ => ?_⟩
  obtain ⟨g₁, hg₁, hgb⟩ := hD k hk l
  set Q := ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' l))) (locOpInf (om (k, 1)) f)) y with hQ
  set R := ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E (l : AE F E) i).1 v‖ with hR
  set A := 1 + ∑ w, ‖piInf (B.emb w) (l : AE F E)‖ with hA
  have hR0 : 0 ≤ R := by positivity
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hQc : g₁ y = Q * c := (hg₁ y).trans (key k hk l)
  have h1 : ‖Q‖ * ‖c‖ ≤ |D| * (1 + R) ^ (-(N : ℝ)) := by
    rw [← norm_mul, ← hQc]
    refine (SchwartzMap.norm_le_seminorm ℂ g₁ y).trans (hgb.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2 : (1 + R) ^ (-(N : ℝ)) * A ^ N ≤ (1 + Mb) ^ N := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by rw [mul_comm]; exact hMb _) N
  have hApos : 0 < A ^ N := by positivity
  rw [le_div_iff₀ hApos]
  have h3 : ‖Q‖ ≤ ‖c‖⁻¹ * (|D| * (1 + R) ^ (-(N : ℝ))) := by
    rw [le_inv_mul_iff₀ hcpos, mul_comm]
    exact h1
  calc ‖Q‖ * A ^ N ≤ ‖c‖⁻¹ * (|D| * (1 + R) ^ (-(N : ℝ))) * A ^ N :=
        mul_le_mul_of_nonneg_right h3 hApos.le
    _ = ‖c‖⁻¹ * |D| * ((1 + R) ^ (-(N : ℝ)) * A ^ N) := by ring
    _ ≤ ‖c‖⁻¹ * |D| * (1 + Mb) ^ N := mul_le_mul_of_nonneg_left h2 (by positivity)
end GlobalTheory.ConeArchDecay
