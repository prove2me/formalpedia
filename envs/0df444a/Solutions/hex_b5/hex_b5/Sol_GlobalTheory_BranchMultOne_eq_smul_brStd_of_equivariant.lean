-- Prove2me | solution 1 for GlobalTheory.BranchMultOne.eq_smul_brStd_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:42.448541+00:00
-- url     : https://prove2.me/submissions/d00b746d-695b-41ae-8774-95ba4660ec83

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariant
import Theorems.hex_ee.hex_85.Thm_GlobalTheory_BranchMultOne_repr_partCoord
import Theorems.hex_f3.hex_54.Thm_GlobalTheory_BranchMultOne_partCoord_rhoK
import Theorems.hex_78.hex_88.Thm_GlobalTheory_BranchMultOne_factorIncl_bSq
import Theorems.hex_02.hex_2b.Thm_GlobalTheory_BranchMultOne_factorIncl_sqRep
import Theorems.hex_90.hex_8a.Thm_GlobalTheory_BranchMultOne_eq_mul_prod_of_slices
import Theorems.hex_ea.hex_47.Thm_GlobalTheory_BranchMultOne_brOneRep_ne_zero
import Theorems.hex_4c.hex_0c.Thm_GlobalTheory_BranchMultOne_brStd_bVV
import Theorems.hex_74.hex_04.Thm_GlobalTheory_BranchMultOne_resRep_id_apply
import Theorems.hex_ec.hex_76.Thm_GlobalTheory_BranchMultOne_smallRep_id_apply
import Theorems.hex_3f.hex_9b.Thm_GlobalTheory_BranchMultOne_embGL_update
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_db.hex_0e.Thm_Formalism_L2_Ker_interlace_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_42.hex_71.Thm_GlobalTheory_Branching_comult_id
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff
import Theorems.hex_bf.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OnePlaceBranching_interlace_iff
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BranchMultOne
namespace GlobalTheory.BranchMultOne
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1), 1 ≤ n →
    ∀ (Λ : ι → DomWeight N) (σ : ι → DomWeight n), (∀ τ, Formalism.L2.Col.Br.Interlace hN (Λ τ) (σ τ)) →
    (∀ τ, Formalism.L2.Col.Br.SameShift (Λ τ) (σ τ)) → ∀ φ : VV ℂ Λ →ₗ[ℂ] VV ℂ σ,
    (∀ (g : ι → GL (Fin n) ℂ) (v : VV ℂ Λ), φ (rhoK Λ (fun τ => Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ n N hN.symm (g τ)) v) =
      rhoK σ g (φ v)) → ∃ c : ℂ, φ = c • Formalism.L2.Col.Br.brStd hN Λ σ := by
  intro ι _ N n hN _ Λ σ hI hS φ hφ
  classical
  let B : ∀ τ, Formalism.GradedWeylDivisibility.ssIdx n n (σ τ).natW → Formalism.GradedWeylDivisibility.ssIdx N N (Λ τ).natW → ℂ :=
    fun τ => brEntry hN (Λ τ) (σ τ) (hI τ) (hS τ)
  let M : VVIdx σ → VVIdx Λ → ℂ := fun j i => (bVV ℂ σ).repr (φ (bVV ℂ Λ i)) j
  have hslice : ∀ τ₀ (j : VVIdx σ) (i : VVIdx Λ), ∃ c, ∀ l k,
      M (Function.update j τ₀ l) (Function.update i τ₀ k) = c * B τ₀ l k := by
    intro τ₀ j i
    let ψ0 : nablaSq ℂ N (Λ τ₀) →ₗ[ℂ] nablaSq ℂ n (σ τ₀) := partCoord σ τ₀ j ∘ₗ φ ∘ₗ factorIncl Λ τ₀ i
    have hψ : ∀ g, ψ0 ∘ₗ (GlobalTheory.Branching.resRep (MonoidHom.id (GL (Fin n) ℂ)) hN.symm (Λ τ₀)) g =
        (GlobalTheory.Branching.smallRep (MonoidHom.id (GL (Fin n) ℂ)) (σ τ₀)) g ∘ₗ ψ0 := fun g => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, smallRep_id_apply, ψ0]
      rw [resRep_id_apply hN, factorIncl_sqRep, ← partCoord_rhoK, ← hφ, embGL_update hN]
    let ψ : (GlobalTheory.Branching.resRep (MonoidHom.id (GL (Fin n) ℂ)) hN.symm (Λ τ₀)).IntertwiningMap
        (GlobalTheory.Branching.smallRep (MonoidHom.id (GL (Fin n) ℂ)) (σ τ₀)) := ⟨ψ0, hψ⟩
    have h1 := (GlobalTheory.Branching.comult_id n N hN.symm (Λ τ₀) (σ τ₀)).1
      ((GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.interlace_iff hN _ _).1 (hI τ₀))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (brOneRep_ne_zero hN (Λ τ₀) (σ τ₀) (hI τ₀) (hS τ₀))).1 h1 ψ
    refine ⟨c, fun l k => ?_⟩
    have h2 := congrArg (fun F : (GlobalTheory.Branching.resRep (MonoidHom.id (GL (Fin n) ℂ)) hN.symm (Λ τ₀)).IntertwiningMap
        (GlobalTheory.Branching.smallRep (MonoidHom.id (GL (Fin n) ℂ)) (σ τ₀)) =>
      (bSq (σ τ₀)).repr (F.toLinearMap (bSq (Λ τ₀) k)) l) hc
    change (bVV ℂ σ).repr (φ (bVV ℂ Λ (Function.update i τ₀ k))) (Function.update j τ₀ l) = c * brEntry hN (Λ τ₀) (σ τ₀) (hI τ₀) (hS τ₀) l k
    rw [← repr_partCoord, ← factorIncl_bSq]
    change _ = (bSq (σ τ₀)).repr (ψ.toLinearMap (bSq (Λ τ₀) k)) l at h2
    have h3 : ((bSq (σ τ₀)).repr (partCoord σ τ₀ j (φ (factorIncl Λ τ₀ i (bSq (Λ τ₀) k))))) l =
        (bSq (σ τ₀)).repr (ψ.toLinearMap (bSq (Λ τ₀) k)) l := rfl
    rw [h3, ← h2]
    show (bSq (σ τ₀)).repr (c • ((brOneRep hN (Λ τ₀) (σ τ₀) (hI τ₀) (hS τ₀)).toLinearMap (bSq (Λ τ₀) k))) l = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨C, hC⟩ := eq_mul_prod_of_slices
    (X := fun τ => Formalism.GradedWeylDivisibility.ssIdx n n (σ τ).natW × Formalism.GradedWeylDivisibility.ssIdx N N (Λ τ).natW)
    (fun τ p => B τ p.1 p.2) (fun ω => M (fun τ => (ω τ).1) (fun τ => (ω τ).2)) (fun τ ω => by
      obtain ⟨c, hc⟩ := hslice τ (fun τ => (ω τ).1) (fun τ => (ω τ).2)
      refine ⟨c, fun x => ?_⟩
      have e1 : (fun τ' => (Function.update ω τ x τ').1) = Function.update (fun τ => (ω τ).1) τ x.1 :=
        funext fun τ' => Function.apply_update (fun _ p => p.1) ω τ x τ'
      have e2 : (fun τ' => (Function.update ω τ x τ').2) = Function.update (fun τ => (ω τ).2) τ x.2 :=
        funext fun τ' => Function.apply_update (fun _ p => p.2) ω τ x τ'
      show M (fun τ' => (Function.update ω τ x τ').1) (fun τ' => (Function.update ω τ x τ').2) = c * B τ x.1 x.2
      rw [e1, e2]
      exact hc x.1 x.2)
  refine ⟨C, (bVV ℂ Λ).ext fun i => (bVV ℂ σ).ext_elem fun j => ?_⟩
  have := hC (fun τ => (j τ, i τ))
  rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, brStd_bVV hN Λ σ hI hS i, Module.Basis.repr_sum_self,
    smul_eq_mul]
  exact this
end GlobalTheory.BranchMultOne
