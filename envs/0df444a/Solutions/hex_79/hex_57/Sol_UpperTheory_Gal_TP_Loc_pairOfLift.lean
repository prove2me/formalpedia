-- Prove2me | solution 1 for UpperTheory.Gal.TP.Loc.pairOfLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:04:43.599152+00:00
-- url     : https://prove2.me/submissions/089d9f5e-04dc-4fa9-886d-a8fb48ae4d70

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_3b.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLift
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SplitFlip_invT_val
import Theorems.hex_aa.hex_b5.Thm_GlobalTheory_SplitFlip_nabs_of_valuation_eq_one
import Theorems.hex_03.hex_66.Thm_GlobalTheory_SplitFlip_valuation_gdet_of_mem_KO
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_c0.hex_f9.Thm_UpperTheory_Gal_TP_Loc_src_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
private theorem lift_key (hK : UpperTheory.Gal.TP.Loc.KeepsSB) (hD : UpperTheory.Gal.TP.Loc.ModelDict)
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
    {ν b : kˣ →* ℂˣ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GL (Fin n) k) V} {π : Representation ℂ (GL (Fin d) k) W}
    {β : SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] V →ₗ[ℂ] W}
    (hβ : ∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Φ Φ' : SB (Matrix (Fin n) (Fin d) k)),
      (Φ' : Matrix (Fin n) (Fin d) k → ℂ) = GlobalTheory.SplitFlip.omA ν b g h Φ → ∀ v : V, β Φ' (σ g v) = π h (β Φ v))
    (g : GL (Fin n) k) (h : GL (Fin d) k) (Φ Φ' : SB (Matrix (Fin n) (Fin d) k))
    (Ψ Ψ' : Matrix (Fin d) (Fin n) k → ℂ)
    (hΦ : ∀ X, (Φ : Matrix (Fin n) (Fin d) k → ℂ) X = Ψ X.transpose)
    (hΦ' : ∀ X, (Φ' : Matrix (Fin n) (Fin d) k → ℂ) X = Ψ' X.transpose)
    (hΨ' : Ψ' = om b⁻¹ g h Ψ) (v : V) :
    β Φ' (src (ν * b) σ g v) = π h (β Φ v) := by
  have hmem : GlobalTheory.SplitFlip.omA ν b (GlobalTheory.SplitFlip.invT g) h (Φ : Matrix (Fin n) (Fin d) k → ℂ)
      ∈ SB (Matrix (Fin n) (Fin d) k) := (hK k n d).1 ν b _ h _ Φ.2
  have hfun : GlobalTheory.SplitFlip.omA ν b (GlobalTheory.SplitFlip.invT g) h (Φ : Matrix (Fin n) (Fin d) k → ℂ)
      = ((ν * b) (Matrix.GeneralLinearGroup.det g) : ℂ) • (Φ' : Matrix (Fin n) (Fin d) k → ℂ) := by
    have hΦf : (Φ : Matrix (Fin n) (Fin d) k → ℂ) = fun Y => Ψ Y.transpose := funext hΦ
    funext X
    rw [hΦf, hD k n d ν b g h Ψ X, Pi.smul_apply, smul_eq_mul, hΦ' X, hΨ']
  have hsub : (⟨_, hmem⟩ : SB (Matrix (Fin n) (Fin d) k))
      = ((ν * b) (Matrix.GeneralLinearGroup.det g) : ℂ) • Φ' := Subtype.ext hfun
  have key := hβ (GlobalTheory.SplitFlip.invT g) h Φ ⟨_, hmem⟩ rfl v
  rw [src_apply, map_smul, ← LinearMap.smul_apply, ← map_smul, ← hsub, key]
private theorem continuous_invT' {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] {n : ℕ} :
    Continuous (GlobalTheory.SplitFlip.invT : GL (Fin n) k →* GL (Fin n) k) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.TP.Loc
theorem _root_.solution :
    UpperTheory.Gal.TP.Loc.LeftSmooth → UpperTheory.Gal.TP.Loc.KeepsSB → UpperTheory.Gal.TP.Loc.ModelDict → UpperTheory.Gal.TP.Loc.Separates → UpperTheory.Gal.TP.Loc.PairOfLift := by
  intro hL hK hD hS k _ _ _ _ n d ν b V _ _ W _ _ σ π hν hb hπ ⟨β, hβ0, hβ⟩
  let tr : SB (Matrix (Fin d) (Fin n) k) → SB (Matrix (Fin n) (Fin d) k) :=
    fun Ψ => ⟨fun X => (Ψ : Matrix (Fin d) (Fin n) k → ℂ) X.transpose, (hK k n d).2 _ Ψ.2⟩
  have tr_add : ∀ Ψ₁ Ψ₂, tr (Ψ₁ + Ψ₂) = tr Ψ₁ + tr Ψ₂ := fun _ _ => rfl
  have tr_smul : ∀ (c : ℂ) Ψ, tr (c • Ψ) = c • tr Ψ := fun _ _ => rfl
  have hsm : ∀ (Ψ : SB (Matrix (Fin d) (Fin n) k)) (F : smoothPart π.dual),
      (F : Module.Dual ℂ W) ∘ₗ β (tr Ψ) ∈ smoothPart (src (ν * b) σ).dual := by
    intro Ψ F
    apply mem_smoothPart_of_nhds
    have hT : {g : GL (Fin n) k | ∀ Y : Matrix (Fin d) (Fin n) k,
        (Ψ : Matrix (Fin d) (Fin n) k → ℂ) (Y * (g : Matrix (Fin n) (Fin n) k))
          = (Ψ : Matrix (Fin d) (Fin n) k → ℂ) Y} ∈ nhds 1 := by
      have hc : Continuous (fun g : GL (Fin n) k => GlobalTheory.SplitFlip.invT g⁻¹) :=
        continuous_invT'.comp continuous_inv
      have h1 : (fun g : GL (Fin n) k => GlobalTheory.SplitFlip.invT g⁻¹) 1 = 1 := by simp
      have hpre := hc.tendsto' 1 1 h1 (hL k n d (tr Ψ))
      filter_upwards [hpre] with g hg Y
      have hval : ((GlobalTheory.SplitFlip.invT g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)
          = (g : Matrix (Fin n) (Fin n) k).transpose := by
        rw [GlobalTheory.SplitFlip.invT_val, inv_inv]
      have hY := hg Y.transpose
      simp only [Set.mem_preimage, Set.mem_setOf_eq] at hY
      simp only [tr, hval, Matrix.transpose_mul, Matrix.transpose_transpose] at hY
      exact hY
    have hK0 : (KO k (Fin n) : Set (GL (Fin n) k)) ∈ nhds 1 :=
      GlobalTheory.SplitFlip.isOpen_KO.mem_nhds (one_mem _)
    have hker : ((detChar (Fin n) b).ker : Set (GL (Fin n) k)) ∈ nhds 1 :=
      (IsSmoothChar.detChar hb).mem_nhds (one_mem _)
    have hab1 : nabs k (1 : kˣ) = 1 := GlobalTheory.SplitFlip.nabs_of_valuation_eq_one (by simp)
    have hfix : {g : GL (Fin n) k | om b⁻¹ g 1 (Ψ : Matrix (Fin d) (Fin n) k → ℂ) = Ψ} ∈ nhds 1 := by
      filter_upwards [hT, hK0, hker] with g hgT hgK hgk
      have hdet : b (Matrix.GeneralLinearGroup.det g) = 1 := hgk
      have hab : nabs k (Matrix.GeneralLinearGroup.det g) = 1 :=
        GlobalTheory.SplitFlip.nabs_of_valuation_eq_one (GlobalTheory.SplitFlip.valuation_gdet_of_mem_KO hgK)
      funext x
      simp [om, hdet, hab, hab1, hgT]
    have hfix' := (continuous_inv.tendsto' (1 : GL (Fin n) k) 1 inv_one) hfix
    filter_upwards [hfix'] with g hg
    apply LinearMap.ext
    intro v
    rw [Representation.dual_apply]
    simp only [Module.Dual.transpose_apply, LinearMap.coe_comp, Function.comp_apply]
    congr 1
    have hk := lift_key hK hD hβ g⁻¹ 1 (tr Ψ) (tr Ψ) Ψ Ψ (fun _ => rfl) (fun _ => rfl) hg.symm v
    simpa using hk
  let B : SB (Matrix (Fin d) (Fin n) k) →ₗ[ℂ] smoothPart π.dual →ₗ[ℂ] smoothPart (src (ν * b) σ).dual :=
    LinearMap.mk₂ ℂ (fun Ψ F => ⟨(F : Module.Dual ℂ W) ∘ₗ β (tr Ψ), hsm Ψ F⟩)
      (fun Ψ₁ Ψ₂ F => by ext v; simp [tr_add])
      (fun c Ψ F => by ext v; simp [tr_smul])
      (fun Ψ F₁ F₂ => by ext v; simp)
      (fun c Ψ F => by ext v; simp)
  refine ⟨B, ?_, ?_⟩
  · intro hB
    obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0, β Φ0 ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hβ0 (LinearMap.ext hc)
    obtain ⟨v, hv⟩ : ∃ v, β Φ0 v ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hΦ0 (LinearMap.ext hc)
    obtain ⟨l, hl⟩ := hS k d W π hπ _ hv
    let Ψ0 : SB (Matrix (Fin d) (Fin n) k) :=
      ⟨fun Y => (Φ0 : Matrix (Fin n) (Fin d) k → ℂ) Y.transpose, (hK k d n).2 _ Φ0.2⟩
    have htr : tr Ψ0 = Φ0 := Subtype.ext (funext fun X => by simp [tr, Ψ0])
    apply hl
    have := congrArg (fun B' : SB (Matrix (Fin d) (Fin n) k) →ₗ[ℂ] smoothPart π.dual →ₗ[ℂ]
      smoothPart (src (ν * b) σ).dual => ((B' Ψ0 l : smoothPart _) : Module.Dual ℂ V) v) hB
    simpa [B, htr] using this
  · intro g h Ψ Ψ' hΨ' F
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have key := lift_key hK hD hβ g h (tr Ψ) (tr Ψ') Ψ Ψ' (fun _ => rfl) (fun _ => rfl) hΨ'
      ((src (ν * b) σ) g⁻¹ v)
    have hv : (src (ν * b) σ) g ((src (ν * b) σ) g⁻¹ v) = v := by
      show ((src (ν * b) σ) g * (src (ν * b) σ) g⁻¹) v = v
      rw [← map_mul]
      simp
    rw [hv] at key
    simp only [B, LinearMap.mk₂_apply, contra_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [key]
    congr 1
    show (π h⁻¹ * π h) _ = _
    rw [← map_mul]
    simp
end UpperTheory.Gal.TP.Loc
