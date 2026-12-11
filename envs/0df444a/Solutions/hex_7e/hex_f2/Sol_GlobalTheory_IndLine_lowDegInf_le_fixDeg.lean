-- Prove2me | solution 1 for GlobalTheory.IndLine.lowDegInf_le_fixDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:01:55.624048+00:00
-- url     : https://prove2.me/submissions/de7a306f-bb6a-496d-a299-d1e60c7d7618

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImageStatement
import Definitions.hex_47.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpanStatement
import Definitions.hex_b8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeLeFixedDegree
import Theorems.hex_d1.hex_79.Thm_GlobalTheory_IndLine_actsD_zero_weil
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IndLine_fockDeg_le_pol
import Theorems.hex_96.hex_be.Thm_GlobalTheory_IndLine_fockDeg_mono
import Theorems.hex_6c.hex_79.Thm_GlobalTheory_IndLine_lowPartInf_ne_bot
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2e.hex_c6.Thm_GlobalTheory_T_fixed_fock_degree_span
import Theorems.hex_5a.hex_43.Thm_GlobalTheory_T_low_part_le_fixed_part_image
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      lowDegInf B G.M R.p ≤ fixDeg B G.M om := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  by_contra hlt
  push_neg at hlt
  have h0 : ∀ f ∈ fockDeg G.M B.ψ B.emb (fixDeg B G.M om), R.p f = 0 := by
    intro f hf
    by_contra hne
    exact Nat.notMem_of_lt_sInf hlt ⟨f, hf, hne⟩
  have hall : ∀ m, ∀ f ∈ fockDeg G.M B.ψ B.emb m, IsKFix B om f → R.p f = 0 := by
    intro m
    induction m with
    | zero => exact fun f hf _ => h0 f (fockDeg_mono _ _ _ (Nat.zero_le _) hf)
    | succ m ih =>
      intro f hf hfix
      by_cases hmD : fixDeg B G.M om ≤ m
      · have hspan := GlobalTheory.T.fixed_fock_degree_span hKP F E σ B a a' G X om om' R Rf hM m hmD f hf hfix
        have hle : Submodule.span ℂ ({g | g ∈ fockDeg G.M B.ψ B.emb m ∧ IsKFix B om g} ∪
            {f₁ | ∃ γ ∈ Lines σ G.W, ∃ g ∈ fockDeg G.M B.ψ B.emb m, IsKFix B om g ∧
              ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) g f₁}) ≤ LinearMap.ker R.p := by
          refine Submodule.span_le.2 ?_
          rintro g (⟨hg, hgfix⟩ | ⟨γ, hγ, g₀, hg₀, hg₀fix, hd⟩)
          · exact ih g hg hgfix
          · have h := hM.real.lie γ hγ g₀ (fockDeg_le_pol _ _ _ _ hg₀) 0 (zero_mem _) g 0 hd
              (actsD_zero_weil om' γ) (by rw [ih g₀ hg₀ hg₀fix, map_zero])
            rw [map_zero] at h
            exact h
        exact hle hspan
      · push_neg at hmD
        exact h0 f (fockDeg_mono _ _ _ hmD hf)
  have hcov := GlobalTheory.T.low_part_le_fixed_part_image hKP F E σ B a a' G X om om' R Rf hM
  have hfixbot : (fixPart B G.M om (lowDegInf B G.M R.p)).map R.p = ⊥ := by
    rw [fixPart, Submodule.map_span, Submodule.span_eq_bot]
    rintro _ ⟨g, ⟨hg, hgfix⟩, rfl⟩
    exact hall _ g hg hgfix
  have hne : lowPartInf B G.M R.p ≠ ⊥ := by
    apply lowPartInf_ne_bot
    haveI := hM.real.nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : R.Pi)
    have hx' : x ∈ (G.M.Pol B.ψ B.emb).map R.p := by rw [hM.real.quot.onto]; trivial
    obtain ⟨f, hf, rfl⟩ := hx'
    exact ⟨f, hf, hx⟩
  exact hne (eq_bot_iff.2 (hcov.trans hfixbot.le))
end GlobalTheory.IndLine
