-- Prove2me | solution 2 for GlobalTheory.WeylCell.U21HeisenbergElement.value_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:19:13.452217+00:00
-- url     : https://prove2.me/submissions/e1b6460c-484c-4f9d-8b21-8b201def720f

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_apply
import Theorems.hex_3f.hex_a7.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_val
import Theorems.hex_f4.hex_b9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_mem_GU_iff
import Theorems.hex_f3.hex_e6.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_monomial_mul_apply
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_mul_opp
import Theorems.hex_20.hex_1c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_mem_KU_of_int
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_heisM_le
import Theorems.hex_aa.hex_ed.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_inv
import Theorems.hex_34.hex_04.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_monomial_entry
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_isBorelU_one
import Theorems.hex_01.hex_f1.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_chiDeltaU_one
import Theorems.hex_0b.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_sq_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_f1.Thm_Formalism_UG_P_fIwasawa_ordL_mul
import Theorems.hex_41.hex_10.Thm_GlobalTheory_BorelUMod_v_eq_exp
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_80.hex_8f.Thm_GlobalTheory_LFun_chiDeltaU_one
import Theorems.hex_c9.hex_57.Thm_GlobalTheory_LFun_isBorelU_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_cd.hex_64.Thm_GlobalTheory_WeylCell_IsWeylRep_inv
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_cellU_last_iff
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.WeylCell.U21HeisenbergElement
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ (α : Fin (n / 2) → ℂ) (φ : GU σ n → ℂ), IsSphericalU q α φ → φ 1 = 1 →
    ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = (α k / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) := by
  intro L _ _ _ ϖ σ q hq n k hk hn y hy hyw α φ hφ hφ1 u0
  obtain ⟨u, hu0⟩ := u0
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := (mem_cellU_last_iff L ϖ σ q hq n k hk hn y hy hyw u).1 hu0
  obtain ⟨hσσ, hσ, -⟩ := hq
  have hn2 : n = 2 * k.val + 3 := by
    have h2 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hn)
    have := k.isLt
    omega
  show φ (y⁻¹ * u) = (α k / (q : ℂ) ^ 2) ^ depthU k u
  unfold depthU cornerU
  have hs : simpleU k = Equiv.swap (lo k) (lo k).rev := by unfold simpleU; rw [if_neg hk]
  set a : Fin n := lo k with ha
  set a' : Fin n := a.rev with ha'
  have hav : a.val = k.val := rfl
  have ha'v : a'.val = k.val + 2 := by rw [ha', Fin.val_rev]; omega
  obtain ⟨m, hmv⟩ : ∃ m : Fin n, m.val = k.val + 1 := ⟨⟨k.val + 1, by omega⟩, rfl⟩
  have haa' : a ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have ham : a ≠ m := fun h => by have := congrArg Fin.val h; omega
  have hma' : m ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have hra : a'.rev = a := by rw [ha', Fin.rev_rev]
  have hrm : m.rev = m := Fin.ext (by rw [Fin.val_rev]; omega)
  set b := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a m with hb
  set d := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) m a' with hd
  set c := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' with hc
  have hU : (u : GL (Fin n) L) = Heisenberg₂ ham hma' haa' b d c := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [heis_val, heisM_apply]
    by_cases h1 : a = i ∧ m = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp [ham, ham.symm, hma'.symm, hb]
    by_cases h2 : m = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [ham, hma', hd]
    by_cases h3 : a = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h3
      simp [ham.symm, hma', haa', hc]
    rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero, add_zero]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne]
      refine hu3 i j h ?_
      simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff] at h h1 h2 h3 ⊢
      omega
    · rw [if_pos rfl]; exact hu2 i
    · rw [if_neg h.ne']; exact hu1 i j h
  obtain ⟨hσd, hσb, hσc⟩ := (heis_mem_GU_iff σ ham hma' haa' ha'.symm hrm b d c).1 (hU ▸ u.2)
  obtain ⟨hvd, hvb⟩ := v_sq_le hσ hσb hσc
  clear_value b d c
  by_cases hv : Valued.v c ≤ 1
  · have hb1 : Valued.v b ≤ 1 := by
      by_contra h
      push Not at h
      exact absurd (hvb.trans hv) (not_le.2 (one_lt_mul'' h h))
    have huK : u ∈ KU σ n := mem_KU_of_int hσ u fun s t => by
      rw [hU, heis_val]; exact v_heisM_le _ _ _ hb1 (hvd ▸ hb1) hv s t
    have h := hφ 1 1 (y⁻¹ * u) (isBorelU_one σ n) (mul_mem (inv_mem hy) huK)
    rw [one_mul, one_mul] at h
    have h0 : (-ordL c).toNat = 0 := by
      by_cases h0 : c = 0
      · rw [h0]; simp [ordL]
      · rw [GlobalTheory.BorelUMod.v_eq_exp h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
        omega
    rw [h, chiDeltaU_one, hφ1, one_mul, h0, pow_zero]
  push Not at hv
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hv; exact not_lt_of_ge zero_le' hv
  have he0 : σ c ≠ 0 := (map_ne_zero σ).2 hc0
  have hvc0 : Valued.v c ≠ 0 := (map_ne_zero _).2 hc0
  have hbc : Valued.v b ≤ Valued.v c := by
    rcases le_total (Valued.v b) 1 with h | h
    · exact h.trans hv.le
    · exact (le_mul_of_one_le_left' h).trans hvb
  have hℓ : Heisenberg₂ hma'.symm ham.symm haa'.symm (-b / c) (-d / σ c) (σ c)⁻¹ ∈ GU σ n := by
    rw [heis_mem_GU_iff σ _ _ _ hra hrm]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_div₀, map_neg, hσd, hσσ]; ring
    · rw [map_div₀, map_neg, hσb]; ring
    · rw [map_inv₀, hσσ]
      field_simp
      linear_combination hσc
  let κ : GU σ n := ⟨_, hℓ⟩
  have hκ : κ ∈ KU σ n := mem_KU_of_int hσ κ fun s t => by
    refine v_heisM_le _ _ _ ?_ ?_ ?_ s t
    · rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_div₀, Valuation.map_neg, hσ, hvd]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_inv₀, hσ]; exact inv_le_one_of_one_le₀ hv.le
  set Pb : GU σ n := y⁻¹ * u * κ with hPb
  have e : Pb * 1 * κ⁻¹ = y⁻¹ * u := by rw [hPb]; group
  have hyK : (y : GL (Fin n) L) ∈ GLint (Fin n) (intL L) := hy.2
  have hyiw := IsWeylRep.inv hyw
  set M : Matrix (Fin n) (Fin n) L := heisM a m a' b d c * heisM a' m a (-b / c) (-d / σ c) (σ c)⁻¹ with hMdef
  have hM := heisM_mul_opp ham hma' haa' b d c (-b / c) (-d / σ c) (σ c)⁻¹
    (by field_simp; linear_combination hσc) (by field_simp; ring) (by field_simp; ring)
  rw [← hMdef] at hM
  have hP : ∀ i j, (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j =
      (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) *
        M (Equiv.swap a a' i) j := by
    intro i j
    have : (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
        (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * M := by
      rw [hPb, hMdef, ← heis_val ham hma' haa' b d c, ← heis_val hma'.symm ham.symm haa'.symm, ← hU]
      simp [Matrix.mul_assoc, κ]
    rw [this, monomial_mul_apply hyiw, inv_inv, hs]
  have hunit : ∀ i, (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) ≠ 0 ∧
      ordL ((((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i)) = 0 :=
    fun i => by
      have := ordL_monomial_entry hyiw (inv_mem hyK) i
      rwa [inv_inv, hs] at this
  clear_value M
  have hB : IsBorelU Pb := by
    intro i j hji
    have hj : j.val < i.val := hji
    rw [hP, hM]
    apply mul_eq_zero_of_right
    have n1 : ∀ s t : Fin n, s.val ≠ t.val → ¬ s = t := fun s t h e => h (congrArg Fin.val e)
    by_cases h1 : i = a
    · rw [h1] at hj
      rw [h1, Equiv.swap_apply_left]
      simp [n1 a' j (by omega), n1 a j (by omega), n1 m j (by omega)]
    by_cases h2 : i = a'
    · rw [h2] at hj
      rw [h2, Equiv.swap_apply_right]
      simp [n1 a' j (by omega), ham.symm, haa'.symm]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases h3 : i = m
    · rw [h3] at hj
      rw [h3]
      simp [n1 a' j (by omega), n1 m j (by omega), ham, hma'.symm]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, n1 i j (by omega)]
  rw [← e, hφ Pb 1 κ⁻¹ hB (inv_mem hκ), hφ1, mul_one]
  have hdiag : ∀ i : Fin n, i.val < k.val →
      ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) = 0 := by
    intro i hi
    have h1 : a ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h2 : a' ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h3 : m ≠ i := fun h => by have := congrArg Fin.val h; omega
    have := (hunit i).2
    rw [hP, hM]
    rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm] at this ⊢
    simpa [h1, h2, h3] using this
  have hdiag_a : ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) = -ordL c := by
    obtain ⟨h1, h2⟩ := hunit a
    have h3 : M (Equiv.swap a a' a) a = (σ c)⁻¹ := by
      rw [Equiv.swap_apply_left, hM]
      simp [haa', haa'.symm, ham.symm, hma']
    have h4 : ordL (σ c) = ordL c := by simp only [ordL, hσ]
    rw [hP, h3, P.fIwasawa_ordL_mul _ _ h1 (inv_ne_zero he0), h2, ordL_inv he0, zero_add, h4]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, -ordL c = D := by
    rw [GlobalTheory.BorelUMod.v_eq_exp hc0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv
    exact Int.eq_ofNat_of_zero_le hv.le
  unfold chiDeltaU
  rw [Finset.prod_eq_single k]
  · rw [dif_pos (by omega)]
    show α k ^ ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) *
        (q : ℂ) ^ (-(ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a)) *
          ((n : ℤ) - 1 - 2 * (k.val : ℤ))) = _
    have e3 : -(D : ℤ) * ((n : ℤ) - 1 - 2 * (k.val : ℤ)) = -((2 * D : ℕ) : ℤ) := by
      rw [show (n : ℤ) - 1 - 2 * (k.val : ℤ) = 2 by omega]; push_cast; ring
    rw [hdiag_a, hD, e3, Int.toNat_natCast, zpow_neg, zpow_natCast, zpow_natCast, div_pow, ← pow_mul, div_eq_mul_inv]
  · intro i _ hik
    have hi : i.val < k.val := by
      have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      omega
    rw [dif_pos (by omega), hdiag _ hi]
    simp
  · simp
end GlobalTheory.WeylCell.U21HeisenbergElement
