-- Prove2me | solution 1 for GlobalTheory.ThetaKerMaxInf.le_ker_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:23:08.991003+00:00
-- url     : https://prove2.me/submissions/6f4c3e61-7fc5-4c2a-bb1b-df81f6fba513

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_71.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentityStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperThetaSubmoduleInKernel
import Theorems.hex_be.hex_9b.Thm_GlobalTheory_ThetaKerMaxInf_actsD_sub
import Theorems.hex_f2.hex_40.Thm_GlobalTheory_ThetaKerMaxInf_acts_sub
import Theorems.hex_12.hex_9f.Thm_GlobalTheory_ThetaKerMaxInf_det_ne_zero_of_triple
import Theorems.hex_67.hex_f3.Thm_GlobalTheory_ThetaKerMaxInf_chars_quot
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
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
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_62.hex_aa.Thm_GlobalTheory_T_matched_pair_theta_identity
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_real_line_polynomial_equivariance
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaKerMaxInf
namespace GlobalTheory.ThetaKerMaxInf
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a')
    (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W)
    (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ P : Submodule ℂ (SInf F (Fin a × Fin (a + a'))),
    GlobalTheory.Published.ThetaSubInf G.M B.ψ B.emb om P → P ≠ G.M.Pol B.ψ B.emb → P ≤ LinearMap.ker R.p := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM P hP hne
  have hKr : GlobalTheory.Published.ThetaSubInf G.M B.ψ B.emb om (G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p) := by
    first
      | exact GlobalTheory.T.matched_pair_theta_identity F E σ B a a' G X om om' R Rf hM
      | exact GlobalTheory.T.matched_pair_theta_identity hKP F E σ B a a' G X om om' R Rf hM
  obtain ⟨-, -, hstW, hstK⟩ := GlobalTheory.T.real_line_polynomial_equivariance hKP F E σ B a a' G X om om' hM.triple
  have hT := hM.triple

  have hKne : G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p ≠ G.M.Pol B.ψ B.emb := by
    intro h
    have hn := hM.real.nontriv
    have h0 : (G.M.Pol B.ψ B.emb).map R.p = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨f, hf, rfl⟩
      rw [← h] at hf
      exact (Submodule.mem_bot ℂ).2 hf.2
    exact bot_ne_top (h0.symm.trans hM.real.quot.onto)

  obtain ⟨hdV, hdW⟩ := det_ne_zero_of_triple hT
  obtain ⟨hres, hhecke⟩ := chars_quot hT.chars
  have hHowe := (hKP.howeDualityReal F E σ hT.base.cm a (a + a') G.V G.W G.M B.ψ X.β (X.β / X.α) om hT.base.std
    hT.geo.hV.herm hdV hT.geo.hW.skew hdW hT.chars.resβ hres hT.chars.heckeβ hhecke hT.weil B.emb hT.geo.hV.cartan
    hT.geo.hW.cartan).2 P _ hP hKr hne hKne

  have hmem : ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ g ∈ P, ∀ f₁ g₁ : SInf F (Fin a × Fin (a + a')), g₁ ∈ P → R.p f = R.p g →
      f - g ≠ 0 → (f - g ∈ G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p → f₁ - g₁ ∈ G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p) →
      R.p f₁ ∈ P.map R.p := by
    intro f hf g hg f₁ g₁ hg₁ hpg _ himp
    have hk : f - g ∈ G.M.Pol B.ψ B.emb ⊓ LinearMap.ker R.p :=
      Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hf (hP.1 hg), LinearMap.mem_ker.2 (by rw [map_sub, hpg, sub_self])⟩
    have h0 : R.p (f₁ - g₁) = 0 := (himp hk).2
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.mem_map_of_mem hg₁
  have hlie : ∀ γ ∈ Lines σ G.W, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ → R.p f ∈ P.map R.p → R.p f₁ ∈ P.map R.p := by
    rintro γ hγ f hf f₁ hd ⟨g, hg, hpg⟩
    obtain ⟨g₁, -, hgd, huniq⟩ := hstW γ hγ g (hP.1 hg)
    have hg₁ : g₁ ∈ P := hP.2.2.2.1 γ hγ g hg g₁ hgd
    by_cases hfg : f - g = 0
    · obtain rfl : f = g := sub_eq_zero.mp hfg
      rw [huniq f₁ hd]
      exact Submodule.mem_map_of_mem hg₁
    · exact hmem f hf g hg f₁ g₁ hg₁ hpg.symm hfg fun hk =>
        hKr.2.2.2.1 γ hγ _ hk _ (actsD_sub (fun t => om (1, γ (Multiplicative.ofAdd t))) hfg hd hgd)
  have hcpt : ∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
      Acts (evI F) (om (1, k)) f f₁ → R.p f ∈ P.map R.p → R.p f₁ ∈ P.map R.p := by
    rintro k hk f hf f₁ hd ⟨g, hg, hpg⟩
    obtain ⟨g₁, -, hgd, huniq⟩ := hstK k hk g (hP.1 hg)
    have hg₁ : g₁ ∈ P := hP.2.2.2.2 k hk g hg g₁ hgd
    by_cases hfg : f - g = 0
    · obtain rfl : f = g := sub_eq_zero.mp hfg
      rw [huniq f₁ hd]
      exact Submodule.mem_map_of_mem hg₁
    · exact hmem f hf g hg f₁ g₁ hg₁ hpg.symm hfg fun hk' =>
        hKr.2.2.2.2 k hk _ hk' _ (acts_sub (om (1, k)) hfg hd hgd)
  rcases hM.real.irred (P.map R.p) hlie hcpt with h | h
  · intro x hx
    have : R.p x ∈ P.map R.p := Submodule.mem_map_of_mem hx
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  · exfalso
    apply hHowe
    refine le_antisymm (sup_le hP.1 inf_le_left) fun f hf => ?_
    obtain ⟨g, hg, hpg⟩ : R.p f ∈ P.map R.p := h ▸ Submodule.mem_top
    have hfg : f = g + (f - g) := by abel
    rw [hfg]
    exact Submodule.add_mem_sup hg
      (Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hf (hP.1 hg), LinearMap.mem_ker.2 (by rw [map_sub, hpg, sub_self])⟩)
end GlobalTheory.ThetaKerMaxInf
