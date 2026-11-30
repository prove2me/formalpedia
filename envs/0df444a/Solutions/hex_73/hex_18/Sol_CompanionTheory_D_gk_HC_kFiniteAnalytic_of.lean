-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.kFiniteAnalytic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:49:05.198815+00:00
-- url     : https://prove2.me/submissions/1d62b84c-5ae8-42c2-a06b-d8147b9580db

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_1a.hex_40.Thm_CompanionTheory_D_gk_HC_Jm_sq_A
import Theorems.hex_4b.hex_c1.Thm_CompanionTheory_D_gk_HC_exists_logG_A
import Theorems.hex_04.hex_4a.Thm_CompanionTheory_D_gk_HC_exists_series_A
import Theorems.hex_e5.hex_66.Thm_CompanionTheory_D_gk_HC_UJset_mul_mem
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hK : KFSm) (hW : WordBd) : GlobalTheory.Published.KFiniteAnalyticUJ := by
  intro n ε H _ _ _ _ σ hσ hI v hv g₀ hg₀
  have hvs : v ∈ smD ε σ := (hK n ε H σ hσ hI).1 v hv
  obtain ⟨C, hC, hb⟩ := hW n ε H σ hσ hI ⟨v, hvs⟩ hv
  obtain ⟨Φ, hΦa, hΦ⟩ := exists_series_A hσ ⟨v, hvs⟩ hC hb
  obtain ⟨L, hLa, hL1, hL⟩ := exists_logG_A ε
  have hJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Jm_sq_A
  have hg : g₀ᴴ * Formalism.REAL.Jm ε * g₀ = Formalism.REAL.Jm ε := hg₀
  have hg' : g₀ᴴ * (Formalism.REAL.Jm ε * g₀) = Formalism.REAL.Jm ε := by
    rw [← Matrix.mul_assoc]
    exact hg
  have hB : (Formalism.REAL.Jm ε * g₀ᴴ * Formalism.REAL.Jm ε) * g₀ = 1 := by
    simp only [Matrix.mul_assoc]
    rw [hg', hJ]
  have hdet : IsUnit g₀.det := Matrix.isUnit_det_of_left_inverse hB
  have hr : g₀ * g₀⁻¹ = 1 := Matrix.mul_nonsing_inv g₀ hdet
  have hl : g₀⁻¹ * g₀ = 1 := Matrix.nonsing_inv_mul g₀ hdet
  have hgi : g₀⁻¹ ∈ Formalism.MainNotions.S.UJset ε := by
    show (g₀⁻¹)ᴴ * Formalism.REAL.Jm ε * g₀⁻¹ = Formalism.REAL.Jm ε
    calc (g₀⁻¹)ᴴ * Formalism.REAL.Jm ε * g₀⁻¹ = (g₀⁻¹)ᴴ * (g₀ᴴ * Formalism.REAL.Jm ε * g₀) * g₀⁻¹ := by rw [hg]
      _ = (g₀ * g₀⁻¹)ᴴ * Formalism.REAL.Jm ε * (g₀ * g₀⁻¹) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by
          rw [hr]
          simp
  let ℓ : (Fin n → Fin n → ℂ) →ₗ[ℝ] (Fin n → Fin n → ℂ) :=
    { toFun := fun z => Matrix.of.symm (g₀⁻¹ * Matrix.of z)
      map_add' := fun x y => Matrix.mul_add g₀⁻¹ (Matrix.of x) (Matrix.of y)
      map_smul' := fun r x => Matrix.mul_smul g₀⁻¹ r (Matrix.of x) }
  let ψ := LinearMap.toContinuousLinearMap ℓ
  have hψ0 : ψ (Matrix.of.symm g₀) = Matrix.of.symm 1 := congrArg Matrix.of.symm hl
  have hΦev : ∀ᶠ Y in 𝓝 (0 : Fin n → Fin n → ℂ), AnalyticAt ℝ Φ Y ∧
      (inG ε (Matrix.of Y) → Φ Y = σ (NormedSpace.exp (Matrix.of Y)) v) :=
    hΦa.eventually_analyticAt.and hΦ
  have hLt : Tendsto L (𝓝 (Matrix.of.symm 1)) (𝓝 0) := by
    have h := hLa.continuousAt.tendsto
    rwa [hL1] at h
  obtain ⟨t, ht, hto, ht1⟩ :=
    eventually_nhds_iff.1 ((hLa.eventually_analyticAt.and hL).and (hLt.eventually hΦev))
  refine ⟨ψ ⁻¹' t, fun z => σ g₀ (Φ (L (ψ z))), hto.preimage ψ.continuous, ?_, ?_, ?_⟩
  · show ψ (Matrix.of.symm g₀) ∈ t
    rw [hψ0]
    exact ht1
  · intro z hz
    obtain ⟨⟨hLz, _⟩, hΦz, _⟩ := ht _ hz
    have hA : AnalyticAt ℝ (L ∘ ψ) z := hLz.comp (ψ.analyticAt z)
    have hA' : AnalyticAt ℝ (Φ ∘ (L ∘ ψ)) z := AnalyticAt.comp (f := L ∘ ψ) hΦz hA
    exact AnalyticAt.comp (f := Φ ∘ (L ∘ ψ)) (((σ g₀).restrictScalars ℝ).analyticAt _) hA'
  · intro z hz hzU
    obtain ⟨⟨_, hexp, hin⟩, _, hΦ'⟩ := ht _ hz
    have hmem : Matrix.of (ψ z) ∈ Formalism.MainNotions.S.UJset ε := UJset_mul_mem hgi hzU
    have h1 := hΦ' (hin hmem)
    rw [hexp] at h1
    have h2 := hσ.1.2 g₀ hg₀ _ hmem
    have h3 : g₀ * Matrix.of (ψ z) = Matrix.of z := by
      show g₀ * (g₀⁻¹ * Matrix.of z) = Matrix.of z
      rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
    show (σ (Matrix.of z)) v = σ g₀ (Φ (L (ψ z)))
    rw [h1, ← h3, h2]
    rfl
end CompanionTheory.D.gk.HC
