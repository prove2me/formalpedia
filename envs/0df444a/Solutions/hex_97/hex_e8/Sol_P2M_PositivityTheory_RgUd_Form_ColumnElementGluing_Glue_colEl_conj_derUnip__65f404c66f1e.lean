-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:45:59.269741+00:00
-- url     : https://prove2.me/submissions/7b9239c7-7bba-481f-a16d-a9b0eae2d0d0

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_ff.hex_9b.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_inv
import Theorems.hex_76.hex_e1.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_padV_neg
import Theorems.hex_8f.hex_19.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_padV_of_ge
import Theorems.hex_d6.hex_07.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_derUnip_anti
import Theorems.hex_2b.hex_f4.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_apply
import Theorems.hex_c6.hex_9b.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_mul_apply
import Theorems.hex_90.hex_31.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_mul_colEl_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
theorem _root_.solution (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k)
    (u' : derUnip k N (m + 2)) :
    ∃ hm : colEl k m N h x * (u' : GL (Fin N) k) * (colEl k m N h x)⁻¹ ∈ derUnip k N (m + 2),
      lvlChar k ψ N (m + 2) ⟨_, hm⟩ = lvlChar k ψ N (m + 2) u' := by
  obtain ⟨u, hu⟩ := u'
  have B := (mem_derUnip_iff u).mp hu
  have hu1 : u ∈ derUnip k N (m + 1) := derUnip_anti (by omega) hu
  have hcne : ∀ l : Fin N, (l : ℕ) < m + 1 → cIdx h ≠ l := fun l hl e => by
    have := congrArg Fin.val e
    simp only [cIdx] at this
    omega
  have hA : ∀ i l : Fin N, (l : ℕ) < m + 2 →
      ((colEl k m N h x * u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i l =
        (1 : Matrix (Fin N) (Fin N) k) i l + padV h x i * (1 : Matrix (Fin N) (Fin N) k) (cIdx h) l := by
    intro i l hl
    rw [Units.val_mul, colEl_mul_apply, B.2 i l hl, B.2 (cIdx h) l hl]
  have hmv : ∀ i, (((colEl k m N h x * u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) *ᵥ padV h (-x)) i =
      padV h (-x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · by_cases hi : (i : ℕ) < m + 1
      · rw [hA i i (by omega), Matrix.one_apply_eq, Matrix.one_apply_ne (hcne i hi), mul_zero, add_zero,
          one_mul]
      · rw [padV_of_ge h _ i (by omega), mul_zero]
    · intro l _ hli
      by_cases hl : (l : ℕ) < m + 1
      · rw [hA i l (by omega), Matrix.one_apply_ne (Ne.symm hli), Matrix.one_apply_ne (hcne l hl), mul_zero,
          add_zero, zero_mul]
      · rw [padV_of_ge h _ l (by omega), mul_zero]
    · simp
  have hv : ∀ i j : Fin N,
      ((colEl k m N h x * u * (colEl k m N h x)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
        ((colEl k m N h x * u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j +
          if j = cIdx h then padV h (-x) i else 0 := by
    intro i j
    rw [colEl_inv, Units.val_mul, mul_colEl_apply, hmv]
  have hmem : colEl k m N h x * u * (colEl k m N h x)⁻¹ ∈ derUnip k N (m + 2) := by
    have hv1 : colEl k m N h x * u * (colEl k m N h x)⁻¹ ∈ derUnip k N (m + 1) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (colEl_mem_derUnip' h x) hu1)
        (Subgroup.inv_mem _ (colEl_mem_derUnip' h x))
    have A := (mem_derUnip_iff _).mp hv1
    rw [mem_derUnip_iff]
    refine ⟨A.1, fun i j hj => ?_⟩
    rw [hv i j, hA i j hj]
    by_cases hjc : j = cIdx h
    · subst hjc
      rw [if_pos rfl, Matrix.one_apply_eq, mul_one, padV_neg, Pi.neg_apply, add_neg_cancel_right]
    · rw [if_neg hjc, Matrix.one_apply_ne (fun e => hjc e.symm), mul_zero, add_zero, add_zero]
  refine ⟨hmem, ?_⟩
  rw [lvlChar_apply, lvlChar_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  show ((colEl k m N h x * u * (colEl k m N h x)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) p.1 p.2 =
    (u : Matrix (Fin N) (Fin N) k) p.1 p.2
  have hpc : p.2 ≠ cIdx h := fun e => by
    have := congrArg Fin.val e
    simp only [cIdx] at this
    omega
  rw [hv, if_neg hpc, add_zero, Units.val_mul, colEl_mul_apply, padV_of_ge h _ _ (by omega), zero_mul,
    add_zero]
end PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
