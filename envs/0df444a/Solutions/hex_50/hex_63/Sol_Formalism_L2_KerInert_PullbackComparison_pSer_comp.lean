-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.pSer_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:20:06.047479+00:00
-- url     : https://prove2.me/submissions/212ca968-7c2d-4693-b023-742e79685c24

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_e5.hex_c1.Thm_Formalism_L2_KerInert_PullbackComparison_taylor_comp
import Theorems.hex_a5.hex_47.Thm_Formalism_L2_KerInert_PullbackComparison_lamC_alg
import Theorems.hex_98.hex_a7.Thm_Formalism_L2_KerInert_PullbackComparison_isHom_prodQ
import Theorems.hex_e1.hex_5d.Thm_Formalism_L2_KerInert_PullbackComparison_mem_S_iff
import Theorems.hex_33.hex_a4.Thm_Formalism_L2_KerInert_PullbackComparison_coe_prodQ
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable (D : D7) {N N' : ℕ}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (H : VC D N N' → ℂ) (hH : AnalyticOnNhd ℂ H Set.univ)
    (hq : ∀ β, taylor D H β ∈ Qbar)
    (A : VC D N N' →L[ℂ] VC D N N') (hA : ∀ s k, cz D (A (coordV D k)) s ∈ Qbar)
    {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) :
    pSer D lam (H ∘ A) = MvPowerSeries.subst
      (fun s => ((∑ k, lamC lam (cz D (A (coordV D k)) s) • MvPolynomial.X k :
         MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
           MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])) (pSer D lam H) := by
  let a' : (D.what₂.Tau × Fin N' × Fin N) → (D.what₂.Tau × Fin N' × Fin N) → Qbar :=
    fun s k => ⟨cz D (A (coordV D k)) s, hA s k⟩
  let t' : Mono D N N' → Qbar := fun β => ⟨taylor D H β, hq β⟩
  let Q' : Mono D N N' → MvPolynomial (D.what₂.Tau × Fin N' × Fin N) Qbar :=
    fun β => β.prod fun s e => (∑ k, a' s k • MvPolynomial.X k) ^ e
  have hmapC : ∀ β, MvPolynomial.map (algebraMap Qbar ℂ) (Q' β) =
      β.prod fun s e => (∑ k, cz D (A (coordV D k)) s • MvPolynomial.X k) ^ e := by
    intro β
    simp only [Q', Finsupp.prod, map_prod, map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X]
    rfl
  have hmapP : ∀ β, MvPolynomial.map lam (Q' β) =
      β.prod fun s e => (∑ k, lamC lam (cz D (A (coordV D k)) s) • MvPolynomial.X k) ^ e := by
    intro β
    simp only [Q', Finsupp.prod, map_prod, map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← lamC_alg lam (a' s k)]
    rfl
  have hB : MvPowerSeries.HasSubst (fun s => ((∑ k, lamC lam (cz D (A (coordV D k)) s) •
      MvPolynomial.X k : MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
        MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_zero_X, smul_zero,
        Finset.sum_const_zero])
  ext α
  rw [MvPowerSeries.coeff_subst hB]
  show lamC lam (taylor D (H ∘ A) α) = _
  rw [taylor_comp D H hH A α]
  have e1 : (∑ β ∈ Finset.finsuppAntidiag Finset.univ (α.sum fun _ m => m),
      taylor D H β * MvPolynomial.coeff α (β.prod fun s e =>
        (∑ k, cz D (A (coordV D k)) s • MvPolynomial.X k) ^ e)) =
      algebraMap Qbar ℂ (∑ β ∈ Finset.finsuppAntidiag Finset.univ (α.sum fun _ m => m),
        t' β * MvPolynomial.coeff α (Q' β)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, ← MvPolynomial.coeff_map, hmapC β]
    rfl
  rw [e1, lamC_alg, map_sum]
  have hsupp : Function.support (fun d : Mono D N N' => MvPowerSeries.coeff d (pSer D lam H) •
      MvPowerSeries.coeff α (d.prod fun s e => ((∑ k, lamC lam (cz D (A (coordV D k)) s) •
        MvPolynomial.X k : MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
          MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) ^ e)) ⊆
      ((Finset.finsuppAntidiag (Finset.univ : Finset (D.what₂.Tau × Fin N' × Fin N)) (α.sum fun _ m => m) :
        Finset (Mono D N N')) : Set (Mono D N N')) := by
    intro d hd
    by_contra hdS
    apply hd
    show _ • _ = 0
    rw [coe_prodQ, MvPolynomial.coeff_coe, (isHom_prodQ _ d).coeff_eq_zero, smul_zero]
    intro h
    apply hdS
    rw [Finset.mem_coe, mem_S_iff]
    exact h.symm
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_mul, coe_prodQ, MvPolynomial.coeff_coe, ← hmapP β, MvPolynomial.coeff_map, smul_eq_mul]
  congr 1
  rw [← lamC_alg lam (t' β)]
  rfl
end Formalism.L2.KerInert.PullbackComparison
