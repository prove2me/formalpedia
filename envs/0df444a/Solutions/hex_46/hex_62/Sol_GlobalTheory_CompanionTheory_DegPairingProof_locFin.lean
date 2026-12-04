-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.locFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:15:46.446253+00:00
-- url     : https://prove2.me/submissions/ab28722f-b8be-41b2-93aa-612ce6907a05

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_dd.hex_52.Thm_GlobalTheory_CompanionTheory_DegPairingProof_log_le_pos
import Theorems.hex_68.hex_e2.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_mod
import Theorems.hex_d2.hex_24.Thm_GlobalTheory_CompanionTheory_DegPairingProof_nF_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (hW : WedgeF) (hM : MulF) (hP : PairF) {K K' : Type} [NormedField K] [IsUltrametricDist K]
    [NormedField K'] [IsUltrametricDist K'] (ψ : K' ≃+* K) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {n a b : ℕ}
    (V : Matrix (Fin n) (Fin a) K) (U : Matrix (Fin n) (Fin b) K)
    (V' : Matrix (Fin n) (Fin a) K') (U' : Matrix (Fin n) (Fin b) K') (D : Matrix (Fin n) (Fin n) K)
    (h1 : (V'.map ψ)ᵀ * D * V = 0) (h2 : (V'.map ψ)ᵀ * D * U = 0) (h3 : (U'.map ψ)ᵀ * D * V = 0)
    (hV : nF V ≠ 0) (hVU : nF (fromCols V U) ≠ 0) (hV' : nF V' ≠ 0) (hVU' : nF (fromCols V' U') ≠ 0)
    (hc : ((U'.map ψ)ᵀ * D * U).det ≠ 0) :
    Real.log ‖((U'.map ψ)ᵀ * D * U).det‖ ≤
      b * Real.posLog (sz D) + (Real.log (nF (fromCols V U)) - Real.log (nF V)) +
        (Real.log (nF (fromCols V' U')) - Real.log (nF V')) := by
  have hw := hW K (Fin n)
  have hw' := hW K' (Fin n)
  obtain ⟨Y, hY⟩ := hw.quot (Fin a) V ((hw.ne_zero (Fin a) V).1 hV)
  obtain ⟨e1, -, -⟩ := hY (Fin b) U
  obtain ⟨Y', hY'⟩ := hw'.quot (Fin a) V' ((hw'.ne_zero (Fin a) V').1 hV')
  obtain ⟨e2, -, -⟩ := hY' (Fin b) U'
  have hU₁ : (1 - V * Y) * U = U - V * (Y * U) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hU₂ : (1 - V' * Y') * U' = U' - V' * (Y' * U') := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e1' : nF (fromCols V U) = nF V * nF (U - V * (Y * U)) := by rw [← hU₁]; exact e1
  have e2' : nF (fromCols V' U') = nF V' * nF (U' - V' * (Y' * U')) := by rw [← hU₂]; exact e2
  set P := U - V * (Y * U) with hPdef
  set Q := U' - V' * (Y' * U') with hQdef
  have hQmap : Q.map ψ = U'.map ψ - V'.map ψ * (Y' * U').map ψ := by
    rw [hQdef]
    have := Matrix.map_mul (L := V') (M := Y' * U') (f := (ψ : K' →+* K))
    ext i j
    have h := congrFun (congrFun this i) j
    simpa using h
  have hpair : (Q.map ψ)ᵀ * (D * P) = (U'.map ψ)ᵀ * D * U := by
    rw [hQmap]; exact pair_mod _ V _ U D _ _ h1 h2 h3
  have p1 := hP K (Fin n) (Fin b) (Q.map ψ) (D * P)
  have p2 := (hM K (Fin n) (Fin n) (Fin b) P).1 D
  rw [hpair, nF_map ψ hψ] at p1
  simp only [Fintype.card_fin] at p2
  have ht0 : nF P ≠ 0 := fun h => hVU (by rw [e1', h, mul_zero])
  have ht : 0 < nF P := lt_of_le_of_ne (hw.nonneg (Fin b) P) (Ne.symm ht0)
  have hs0 : nF Q ≠ 0 := fun h => hVU' (by rw [e2', h, mul_zero])
  have hs : 0 < nF Q := lt_of_le_of_ne (hw'.nonneg (Fin b) Q) (Ne.symm hs0)
  have hszn : 0 ≤ sz D := by
    unfold sz
    exact Real.iSup_nonneg fun _ => norm_nonneg _
  have hcpos : 0 < ‖((U'.map ψ)ᵀ * D * U).det‖ := norm_pos_iff.2 hc
  have hle : ‖((U'.map ψ)ᵀ * D * U).det‖ ≤ nF Q * (sz D ^ b * nF P) :=
    p1.trans (mul_le_mul_of_nonneg_left p2 hs.le)
  have hS : 0 < sz D ^ b := by
    have hS0 : 0 ≤ sz D ^ b := by positivity
    refine lt_of_le_of_ne hS0 fun h => ?_
    rw [← h, zero_mul, mul_zero] at hle
    exact absurd hle (not_le.2 hcpos)
  have hlog := Real.log_le_log hcpos hle
  rw [Real.log_mul hs.ne' (mul_pos hS ht).ne', Real.log_mul hS.ne' ht.ne', Real.log_pow] at hlog
  have hq : Real.log (nF P) = Real.log (nF (fromCols V U)) - Real.log (nF V) := by
    rw [e1', Real.log_mul hV ht0]; ring
  have hq' : Real.log (nF Q) = Real.log (nF (fromCols V' U')) - Real.log (nF V') := by
    rw [e2', Real.log_mul hV' hs0]; ring
  have hSl : (b : ℝ) * Real.log (sz D) ≤ b * Real.posLog (sz D) :=
    mul_le_mul_of_nonneg_left (log_le_pos _) (Nat.cast_nonneg _)
  rw [← hq, ← hq']
  linarith
end GlobalTheory.CompanionTheory.DegPairingProof
