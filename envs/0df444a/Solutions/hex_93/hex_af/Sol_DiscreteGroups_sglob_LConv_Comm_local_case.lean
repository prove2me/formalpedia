-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.local_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:31.239638+00:00
-- url     : https://prove2.me/submissions/960770bf-4ccc-41d9-8d16-399fa55e90a0

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_0c.hex_60.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_le_of_ker
import Theorems.hex_19.hex_94.Thm_DiscreteGroups_sglob_LConv_Comm_injective_bound
import Theorems.hex_c1.hex_47.Thm_DiscreteGroups_sglob_LConv_Comm_rs_comm
import Theorems.hex_f4.hex_7c.Thm_DiscreteGroups_sglob_LConv_Comm_comm_of_mem
import Theorems.hex_cc.hex_e9.Thm_DiscreteGroups_sglob_LConv_Comm_sub_finrank
import Theorems.hex_1a.hex_80.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_pre_le
import Theorems.hex_cb.hex_7a.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_hom
import Theorems.hex_2b.hex_81.Thm_DiscreteGroups_sglob_LConv_Comm_iSup_range_inv
import Theorems.hex_66.hex_be.Thm_DiscreteGroups_sglob_LConv_Comm_nak
import Theorems.hex_7c.hex_aa.Thm_DiscreteGroups_sglob_LConv_Comm_decomp
import Theorems.hex_b4.hex_d5.Thm_DiscreteGroups_sglob_LConv_Comm_arith_local
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution (l t c : ℕ) (hP : Pl l (t * t) c) (n : ℕ) (IH : IHn l t c n) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hn : finrank ℂ V = n)
    (a : Fin (l + 1) → Module.End ℂ V) (ha : ∀ i j, a i * a j = a j * a i) (μ : Fin (l + 1) → ℂ)
    (N : Fin (l + 1) → ℕ)
    (hs : ¬∃ i, LinearMap.range ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i) ≠ ⊥) :
    t * finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤ n ^ 2 + c * n := by
  simp only [not_exists, not_not] at hs
  let b : Fin (l + 1) → Module.End ℂ V := fun i => a i - algebraMap ℂ (Module.End ℂ V) (μ i)
  have hbmem : ∀ i, b i ∈ Algebra.adjoin ℂ (Set.range a) :=
    fun i => sub_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Subalgebra.algebraMap_mem _ _)
  have hab : ∀ i j, a j * b i = b i * a j := by
    intro i j; show a j * (a i - _) = (a i - _) * a j
    rw [mul_sub, sub_mul, ha j i, Algebra.commutes]
  have hxb : ∀ i, ∀ x ∈ Algebra.adjoin ℂ (Set.range a), x * b i = b i * x :=
    fun i x hx => comm_of_mem a (b i) (fun j => hab i j) hx
  have hbb : ∀ i j, b i * b j = b j * b i := fun i j => hxb j (b i) (hbmem i)
  have hnil : ∀ i, ∃ M : ℕ, b i ^ M = 0 := fun i => ⟨N i, LinearMap.range_eq_bot.1 (hs i)⟩
  obtain ⟨V1, hV1⟩ : ∃ V1 : Submodule ℂ V,
      V1 = ⨆ i ∈ (Finset.univ : Finset (Fin (l + 1))), LinearMap.range (b i) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl V1
  have hdim := Submodule.finrank_add_eq_of_isCompl hL
  rw [hn] at hdim
  have hV1inv : ∀ j, ∀ v ∈ V1, a j v ∈ V1 := by
    rw [hV1]; exact fun j => iSup_range_inv _ b (a j) (fun i => hab i j)

  have hI : finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤ finrank ℂ L * n := by
    rw [← sub_finrank, ← hn, ← finrank_hom L]
    apply injective_bound _ (pre L)
    intro x hx hx0
    have hLk : L ≤ LinearMap.ker x := by
      intro v hv
      have e := LinearMap.congr_fun hx0 ⟨v, hv⟩
      change x v = 0 at e
      exact LinearMap.mem_ker.2 e
    have hU : LinearMap.ker x = ⊤ := by
      apply nak Finset.univ b hbb hnil
      · intro i v hv
        rw [LinearMap.mem_ker] at hv ⊢
        have e : x (b i v) = b i (x v) := LinearMap.congr_fun (hxb i x hx) v
        rw [e, hv, map_zero]
      · rw [← hV1, eq_top_iff, ← hL.sup_eq_top]
        exact sup_le le_sup_right (le_sup_of_le_left hLk)
    exact LinearMap.ker_eq_top.1 hU
  have hle : Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ) ≤
      Algebra.adjoin ℂ (Set.range a) :=
    Algebra.adjoin_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩)
  have hAsup : Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a)) ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ)) ⊔
      (Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map (LinearMap.mulLeft ℂ (b 0)) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := decomp l a (b 0) (μ 0) rfl (hxb 0) (hbmem 0) hle hx
    exact Submodule.add_mem_sup hy (Submodule.mem_map.2 ⟨z, hz, rfl⟩)
  have hmul : finrank ℂ ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map
      (LinearMap.mulLeft ℂ (b 0))) ≤
      finrank ℂ ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map (pre V1)) := by
    apply finrank_map_le_of_ker
    intro x hx hx0
    apply LinearMap.ext; intro v
    have hbv : b 0 v ∈ V1 := by
      rw [hV1]
      exact (le_iSup₂ (f := fun i (_ : i ∈ (Finset.univ : Finset (Fin (l + 1)))) =>
        LinearMap.range (b i)) 0 (Finset.mem_univ 0)) (LinearMap.mem_range_self _ _)
    have e1 := LinearMap.congr_fun hx0 ⟨b 0 v, hbv⟩
    change x (b 0 v) = 0 at e1
    have e2 : (b 0 * x) v = (x * b 0) v := (LinearMap.congr_fun (hxb 0 x hx) v).symm
    show (b 0 * x) v = 0
    rw [e2]; exact e1
  have h3 := finrank_map_pre_le V1 a hV1inv
  have h4 := Submodule.finrank_mono hAsup
  have h5 := Submodule.finrank_add_le_finrank_add_finrank
    (Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ)))
    ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map (LinearMap.mulLeft ℂ (b 0)))
  have eA := sub_finrank (Algebra.adjoin ℂ (Set.range a))
  have eA' := sub_finrank (Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ))
  have hsum2 : finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤
      finrank ℂ (Algebra.adjoin ℂ (Set.range fun j : Fin l => a j.succ)) +
      finrank ℂ (Algebra.adjoin ℂ (Set.range fun j => rs V1 (a j) (hV1inv j))) := by
    omega
  have hA' := hP V (fun j : Fin l => a j.succ) (fun i j => ha i.succ j.succ)
  rw [hn] at hA'
  exact arith_local t c n (finrank ℂ L) (finrank ℂ V1) _ _ _ hdim hI hsum2 hA'
    (fun hm => IH _ (by omega) V1 rfl (fun j => rs V1 (a j) (hV1inv j)) (rs_comm V1 a ha hV1inv))
end DiscreteGroups.sglob.LConv.Comm
