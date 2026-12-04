-- Prove2me | solution 1 for GlobalTheory.BrCompare.fock_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:08:01.616711+00:00
-- url     : https://prove2.me/submissions/b5800636-a72c-4a6a-9db8-bd3b32b97671

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_3d.hex_21.Thm_GlobalTheory_BrCompare_rCap_kill
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_BrCompare_xi_raise
import Theorems.hex_46.hex_65.Thm_GlobalTheory_BrCompare_zcomp_lift
import Theorems.hex_5d.hex_81.Thm_GlobalTheory_BrCompare_chi_eq
import Theorems.hex_b0.hex_16.Thm_GlobalTheory_BrCompare_fock_xi
import Theorems.hex_33.hex_7c.Thm_GlobalTheory_BrCompare_lift_rowE
import Theorems.hex_68.hex_3d.Thm_Formalism_BranchingDeterminantCap_bmG_zero
import Theorems.hex_1f.hex_64.Thm_Formalism_BranchingDeterminantCap_bmK_antitone
import Theorems.hex_d8.hex_f9.Thm_Formalism_BranchingDeterminantCap_bmK_liftW
import Theorems.hex_16.hex_4d.Thm_Formalism_BranchingDeterminantCap_bmK_list_comm
import Theorems.hex_bd.hex_ed.Thm_Formalism_BranchingDeterminantCap_bmLift_add
import Theorems.hex_08.hex_e1.Thm_Formalism_BranchingDeterminantCap_bmLift_smul
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_50.hex_32.Thm_Formalism_BranchingDeterminantCap_bm_IL_of
import Theorems.hex_11.hex_e3.Thm_Formalism_BranchingDeterminantCap_bm_list_eigen
import Theorems.hex_42.hex_60.Thm_Formalism_BranchingDeterminantCap_bm_xi_row
import Theorems.hex_3c.hex_83.Thm_Formalism_BranchingDeterminantCap_capDet_eigen
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c4.hex_b3.Thm_Formalism_L2_DIV_fockBL_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_70.hex_f9.Thm_GlobalTheory_BrCompare_fockB_rowE
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_BrCompare_rE_comm_rCap
import Theorems.hex_99.hex_ad.Thm_GlobalTheory_BrCompare_rE_lead
import Theorems.hex_6b.hex_12.Thm_GlobalTheory_BrCompare_rowE_mem
import Theorems.hex_ef.hex_31.Thm_GlobalTheory_BrCompare_rowWeight_iff
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_T_dualWeyl_le_of_highest_vector_rowOperator_stable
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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
namespace GlobalTheory.BrCompare
theorem _root_.solution {lam sg : Fin n → ℕ} (hI : Interlace (lamZ lam) (fun i => (sg i : ℤ))) (ℓ : List ℤ)
    (hℓ : ∀ u ∈ bmList lam sg, u ∈ ℓ) {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ dualWeyl K n n sg) {G : BP K n}
    (hG : bmLift K n lam (fun s => lam s - sg s) f G) (x : BP K n) (hx : x ∈ dualWeyl K (n + 1) n lam) :
    fockB x ((ℓ.map (rCap K n n)).prod G) * (fockB (hw K le_rfl sg) (hw K le_rfl sg) * (bfact fun s => lam s - sg s : K)) =
      (((ℓ.map (bmChi lam fun s => ((lam s - sg s : ℕ) : ℤ))).prod : ℤ) : K) * fockB (xiB K lam sg) (xiB K lam sg) *
        fockB x (zmon K n (fun s => lam s - sg s) * emb K n f) := by
  have hIL := bm_IL_of lam sg hI
  let M : Submodule K (MvPolynomial (Fin n × Fin n) K) :=
    { carrier := {f | ∃ G, bmLift K n lam (fun s => lam s - sg s) f G ∧ ∀ x ∈ dualWeyl K (n + 1) n lam,
        fockB x ((ℓ.map (rCap K n n)).prod G) *
          (fockB (hw K le_rfl sg) (hw K le_rfl sg) * (bfact fun s => lam s - sg s : K)) =
        (((ℓ.map (bmChi lam fun s => ((lam s - sg s : ℕ) : ℤ))).prod : ℤ) : K) * fockB (xiB K lam sg) (xiB K lam sg) *
          fockB x (zmon K n (fun s => lam s - sg s) * emb K n f)}
      add_mem' := by
        rintro f f' ⟨G, hG, e⟩ ⟨G', hG', e'⟩
        refine ⟨G + G', bmLift_add hG hG', fun x hx => ?_⟩
        have h1 := e x hx
        have h2 := e' x hx
        simp only [map_add, mul_add, ← fockBL_apply] at h1 h2 ⊢
        linear_combination h1 + h2
      zero_mem' := ⟨0, bmG_zero _ _ _ _, fun x _ => by simp [← fockBL_apply]⟩
      smul_mem' := by
        rintro c f ⟨G, hG, e⟩
        refine ⟨c • G, bmLift_smul c hG, fun x hx => ?_⟩
        have h1 := e x hx
        simp only [map_smul, mul_smul_comm, smul_eq_mul, ← fockBL_apply] at h1 ⊢
        linear_combination c * h1 }
  obtain ⟨G', hG', e⟩ : f ∈ M := GlobalTheory.T.dualWeyl_le_of_highest_vector_rowOperator_stable K n sg (bmK_antitone lam sg hIL) M
    ⟨_, bmLift_xi lam sg hIL, fun x hx => by
      rw [bm_list_eigen (rCap K n n) (bmChi lam fun s => ((lam s - sg s : ℕ) : ℤ)) _ (fun u => by
        rw [chi_eq hIL]
        exact capDet_eigen _ u _ (fun j => (sg j : ℤ)) (xi_raise lam sg) fun s => by
          rw [rE, (rowWeight_iff _ _).1 (bm_xi_row lam sg hIL)]; simp [bmRho]), ← fockBL_apply, map_smul, fockBL_apply,
        smul_eq_mul, mul_assoc, fock_xi hI x hx, mul_assoc]⟩
    (by
      rintro a b f ⟨G, hG, e⟩
      refine ⟨_, lift_rowE hG a b, fun x hx => ?_⟩
      rw [← rE_lead, ← Module.End.mul_apply, ← (bmK_list_comm _ _ (fun u => rE_comm_rCap n n u a b) ℓ).eq,
        Module.End.mul_apply, rE, ← fockB_rowE, ← fockB_rowE]
      exact e _ (rowE_mem _ _ hx)) hf
  have hk := rCap_kill hI ℓ hℓ (G - G') (Submodule.sub_mem _ (bmK_liftW hG) (bmK_liftW hG'))
    (by rw [map_sub, zcomp_lift hG, zcomp_lift hG', sub_self])
  rw [map_sub, sub_eq_zero] at hk
  rw [hk]
  exact e x hx
end GlobalTheory.BrCompare
