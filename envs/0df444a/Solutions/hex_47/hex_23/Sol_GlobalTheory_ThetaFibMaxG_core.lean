-- Prove2me | solution 1 for GlobalTheory.ThetaFibMaxG.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:35.851284+00:00
-- url     : https://prove2.me/submissions/814381cb-3d4b-4ee4-bf04-fb92e4840a67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
import Theorems.hex_96.hex_08.Thm_GlobalTheory_ThetaFibMaxG_pureSpanG_deriv
import Theorems.hex_60.hex_34.Thm_GlobalTheory_ThetaFibMaxG_pureSpanG_acts
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_ThetaFibMaxG_iotaG_eq_zero
import Theorems.hex_3a.hex_7e.Thm_GlobalTheory_ThetaFibMaxG_pureSpanG_le
import Theorems.hex_70.hex_ab.Thm_GlobalTheory_ThetaFibMaxG_mem_pre
import Theorems.hex_df.hex_f7.Thm_GlobalTheory_ThetaFibMaxG_exists_img
import Theorems.hex_cf.hex_1f.Thm_GlobalTheory_ThetaFibMaxG_thetaSub_pre
import Theorems.hex_4d.hex_10.Thm_GlobalTheory_ThetaFibMaxG_sup_wstable
import Theorems.hex_a2.hex_01.Thm_GlobalTheory_ThetaFibMaxG_span_top
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_de.hex_43.Thm_Formalism_IndefR_Links_Tw_span_top
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_Translate_mem_pre
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_58.Thm_GlobalTheory_ThetaFibMax_exists_img
import Theorems.hex_28.hex_34.Thm_GlobalTheory_ThetaFibMax_exists_minimal_of_chain
import Theorems.hex_aa.hex_a5.Thm_GlobalTheory_ThetaFibMax_mem_pre
import Theorems.hex_df.hex_f0.Thm_GlobalTheory_ThetaFibMax_span_top
import Theorems.hex_95.hex_b6.Thm_GlobalTheory_ThetaFibMax_sup_wstable
import Theorems.hex_07.hex_04.Thm_GlobalTheory_ThetaFibMax_thetaSub_pre
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N)
variable {B M om Gd N hN}
namespace GlobalTheory.ThetaFibMaxG
theorem _root_.solution
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hGd : ∀ φ, Gd φ → Good M φ)
    (hP1 : ∀ γ ∈ Lines σ Y, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hP2 : ∀ k ∈ KInf σ Y B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (k, 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hP3 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁)
    (hP4 : ∀ k ∈ KInf σ W B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      Acts (evI F) (om (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₂ → f₂ = f₁)
    (hfin : ∀ P : Submodule ℂ (SInf F (Fin n × Fin d)), ∀ v : Pl F, ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ pureSpanG M Gd P,
      om (1, h) Φ ∈ pureSpanG M Gd P)
    (hchain : ∃ L : ℕ, ∀ (m : ℕ) (c : Fin m → Submodule ℂ (SInf F (Fin n × Fin d))), StrictMono c →
      (∀ i, GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om (c i)) → m ≤ L)
    (hsum : ∀ P P', GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P → GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P' →
      P ≠ M.Pol B.ψ B.emb → P' ≠ M.Pol B.ψ B.emb → P ⊔ P' ≠ M.Pol B.ψ B.emb)
    (hNm : GlobalTheory.ThetaFac.IsMaxTh B om (DG B M Gd) N)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Gd φ)
    (P : Submodule ℂ (SInf F (Fin n × Fin d))) (hP : GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P)
    (hne : P ≠ M.Pol B.ψ B.emb) : P ≤ N.comap (GlobalTheory.ThetaFacInf.pureL φ) := by
  classical
  set hN := hNm.stab
  have hexD : ∀ γ ∈ Lines σ W, ∀ Φ ∈ DG B M Gd, ∃ Φ₁ ∈ DG B M Gd,
      ∀ x, HasDerivAt (fun t => om (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0 := fun γ hγ =>
    pureSpanG_deriv M Gd (M.Pol B.ψ B.emb) (fun t => om (1, γ (Multiplicative.ofAdd t))) hstd hGd
      (fun f hf => by obtain ⟨f₁, hf₁, hact, -⟩ := hP3 γ hγ f hf; exact ⟨f₁, hf₁, hact⟩)
  have hkD : ∀ k ∈ KInf σ W B.emb, ∀ Φ ∈ DG B M Gd, om (1, k) Φ ∈ DG B M Gd := fun k hk =>
    pureSpanG_acts M Gd (M.Pol B.ψ B.emb) (om (1, k)) hstd hGd
      (fun f hf => by obtain ⟨f₁, hf₁, hact, -⟩ := hP4 k hk f hf; exact ⟨f₁, hf₁, hact⟩)
  have hPolT : GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om (M.Pol B.ψ B.emb) := by
    refine ⟨le_rfl, fun γ hγ f hf f₁ h => hP1 γ hγ f hf f₁ h,
      fun k hk f hf f₁ h => sub_mem (hP2 k hk f hf f₁ h) hf, fun γ hγ f hf f₁ h => ?_, fun k hk f hf f₁ h => ?_⟩
    · obtain ⟨f₂, hf₂, -, hu⟩ := hP3 γ hγ f hf
      rw [hu f₁ h]; exact hf₂
    · obtain ⟨f₂, hf₂, -, hu⟩ := hP4 k hk f hf
      rw [hu f₁ h]; exact hf₂
  have dich : ∀ P' : Submodule ℂ (SInf F (Fin n × Fin d)), GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P' →
      N ⊔ pureSpanG M Gd P' = N ∨ N ⊔ pureSpanG M Gd P' = DG B M Gd := fun P' hP' =>
    hNm.max _ le_sup_left (sup_le hNm.le (pureSpanG_le M B Gd P' hP'.1))
      (sup_wstable hstd hGd hP3 hP4 P' hP' (hfin P') hNm)
  obtain ⟨L, hL⟩ := hchain
  obtain ⟨Pm, ⟨hPmT, hPmS⟩, hPmin⟩ := exists_minimal_of_chain (GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om) L hL
    {P' | GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P' ∧ N ⊔ pureSpanG M Gd P' = DG B M Gd} (fun _ hx => hx.1)
    (M.Pol B.ψ B.emb) ⟨hPolT, le_antisymm (sup_le hNm.le le_rfl) le_sup_right⟩

  have hatom : ∀ (φ' : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (hφ' : Gd φ')
      (T : Submodule (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN)),
      (∀ q, q ∈ T ↔ ∃ f : M.Pol B.ψ B.emb, f.1 ∈ Pm ∧ iotaG B M om Gd N hN φ' hφ' f = q) → T = ⊥ ∨ IsAtom T := by
    intro φ' hφ' T hT
    by_cases hT0 : T = ⊥
    · exact Or.inl hT0
    right
    refine ⟨hT0, fun T' hT' => ?_⟩
    have hpreT := thetaSub_pre (hN := hN) hstd hGd hP1 hP2 hNm.coinv hexD hkD hφ' Pm hPmT T'
    set pre := Pm ⊓ ((T'.restrictScalars ℂ).comap (iotaG B M om Gd N hN φ' hφ')).map (M.Pol B.ψ B.emb).subtype
      with hpre
    have hpre_ne : pre ≠ Pm := by
      intro he
      apply (lt_iff_le_and_ne.1 hT').2
      refine le_antisymm hT'.le fun q hq => ?_
      obtain ⟨f, hfPm, rfl⟩ := (hT q).1 hq
      have hf : f.1 ∈ pre := by rw [he]; exact hfPm
      obtain ⟨hf', hfT'⟩ := (mem_pre B M om Gd N hN φ' hφ' T' f.1).1 hf.2
      exact hfT'
    have hlt : pre < Pm := lt_of_le_of_ne inf_le_left hpre_ne
    have hSpre : N ⊔ pureSpanG M Gd pre = N :=
      (dich pre hpreT).resolve_right fun h => hPmin pre ⟨hpreT, h⟩ hlt
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨f, hfPm, rfl⟩ := (hT q).1 (hT'.le hq)
    have hfpre : f.1 ∈ pre := ⟨hfPm, (mem_pre B M om Gd N hN φ' hφ' T' f.1).2 ⟨f.2, hq⟩⟩
    have hfN : pure f.1 φ' ∈ N := by
      rw [← hSpre]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨f.1, hfpre, φ', hφ', rfl⟩)
    rw [Submodule.mem_bot]
    exact (iotaG_eq_zero B M om Gd N hN φ' hφ' f).2 hfN

  have hss : IsSemisimpleModule (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN) := by
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    rw [eq_top_iff]
    intro q _
    refine (Submodule.span_le.2 ?_) (span_top (hN := hN) Pm hPmT.1 hPmS q)
    rintro _ ⟨φ', hφ', f, hfPm, rfl⟩
    obtain ⟨T, hT⟩ := exists_img (hN := hN) hstd hGd hP3 hP4 hφ' Pm hPmT
    have hmem : iotaG B M om Gd N hN φ' hφ' f ∈ T := (hT _).2 ⟨f, hfPm, rfl⟩
    rcases hatom φ' hφ' T hT with h0 | ha
    · rw [h0, Submodule.mem_bot] at hmem
      rw [SetLike.mem_coe, hmem]
      exact zero_mem _
    · exact Submodule.mem_sSup_of_mem (isSimpleModule_iff_isAtom.2 ha) hmem

  by_contra hPK
  obtain ⟨f, hfP, hfN⟩ := SetLike.not_le_iff_exists.1 hPK
  obtain ⟨TP, hTP⟩ := exists_img (hN := hN) hstd hGd hP3 hP4 hφ P hP
  have hTP0 : TP ≠ ⊥ := by
    intro h0
    apply hfN
    have h1 := (hTP _).2 ⟨⟨f, hP.1 hfP⟩, hfP, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    exact (iotaG_eq_zero B M om Gd N hN φ hφ ⟨f, hP.1 hfP⟩).1 h1
  obtain ⟨C, hC⟩ := exists_isCompl TP
  have hP'T := thetaSub_pre (hN := hN) hstd hGd hP1 hP2 hNm.coinv hexD hkD hφ (M.Pol B.ψ B.emb) hPolT C
  set P' := M.Pol B.ψ B.emb ⊓ ((C.restrictScalars ℂ).comap (iotaG B M om Gd N hN φ hφ)).map (M.Pol B.ψ B.emb).subtype
    with hP'
  have hP'ne : P' ≠ M.Pol B.ψ B.emb := by
    intro he
    apply hTP0
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨g, hgP, rfl⟩ := (hTP q).1 hq
    have hg : g.1 ∈ P' := by rw [he]; exact g.2
    obtain ⟨_, hgC⟩ := (mem_pre B M om Gd N hN φ hφ C g.1).1 hg.2
    rw [Submodule.mem_bot]
    exact Submodule.disjoint_def.1 hC.disjoint _ hq hgC
  have hsup : P ⊔ P' = M.Pol B.ψ B.emb := by
    refine le_antisymm (sup_le hP.1 hP'T.1) fun g hg => ?_
    have htop : iotaG B M om Gd N hN φ hφ ⟨g, hg⟩ ∈ TP ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 htop
    obtain ⟨p, hpP, rfl⟩ := (hTP a).1 ha
    have hgp : g - p.1 ∈ P' := by
      refine ⟨sub_mem hg p.2, (mem_pre B M om Gd N hN φ hφ C (g - p.1)).2 ⟨sub_mem hg p.2, ?_⟩⟩
      have e : iotaG B M om Gd N hN φ hφ ⟨g - p.1, sub_mem hg p.2⟩ =
          iotaG B M om Gd N hN φ hφ ⟨g, hg⟩ - iotaG B M om Gd N hN φ hφ p := by
        rw [← map_sub]; rfl
      rw [e, ← hac, add_sub_cancel_left]
      exact hc
    have e2 : g = p.1 + (g - p.1) := by abel
    rw [e2]
    exact Submodule.add_mem_sup hpP hgp
  exact hsum P P' hP hP'T hne hP'ne hsup
end GlobalTheory.ThetaFibMaxG
