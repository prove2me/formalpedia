-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.fdegHC_le_dTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:09.146672+00:00
-- url     : https://prove2.me/submissions/1f9d0549-4336-49d6-9e01-81dd8fcb680e

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Theorems.hex_ab.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ncPairs_card_le
import Theorems.hex_35.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_lamAbs_ge_one
import Theorems.hex_05.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_sub_le_lamAbs
import Theorems.hex_2a.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_facProd_mul_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a2.hex_73.Thm_Formalism_MainNotions_StandardLattice_abs_param_sup_nonneg
import Theorems.hex_95.hex_02.Thm_Formalism_MainNotions_StandardLattice_factorial_product_pos
import Theorems.hex_9d.hex_cf.Thm_Formalism_MainNotions_StandardLattice_rho_sub_eq_card_opposite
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
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
private theorem prod_sub_of_lt_eq_facProd (N : ℕ) :
    ∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b), (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) =
      facProd N := by
  have inner : ∀ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b),
      (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = (((N - 1 - (a : ℕ)).factorial : ℕ) : ℝ) := by
    intro a
    rw [Finset.prod_filter]
    have e : ∀ b : Fin N, (if a < b then (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) else 1) =
        (fun k : ℕ => if (a : ℕ) < k then ((k : ℝ) - ((a : ℕ) : ℝ)) else 1) (b : ℕ) := fun b => by
      simp only [Fin.lt_iff_val_lt_val]
    rw [Finset.prod_congr rfl fun b _ => e b,
      Fin.prod_univ_eq_prod_range (fun k : ℕ => if (a : ℕ) < k then ((k : ℝ) - ((a : ℕ) : ℝ)) else 1) N,
      ← Finset.prod_filter]
    have hI : (range N).filter (fun k => (a : ℕ) < k) = Ico ((a : ℕ) + 1) N := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hI, Finset.prod_Ico_eq_prod_range]
    have e2 : ∀ j ∈ range (N - ((a : ℕ) + 1)),
        ((((a : ℕ) + 1 + j : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = ((j + 1 : ℕ) : ℝ) := by
      intro j _
      push_cast
      ring
    rw [Finset.prod_congr rfl e2, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial,
      show N - ((a : ℕ) + 1) = N - 1 - (a : ℕ) by omega]
  rw [Finset.prod_congr rfl fun a _ => inner a,
    Fin.prod_univ_eq_prod_range (fun i => (((N - 1 - i).factorial : ℕ) : ℝ)) N]
  unfold facProd
  exact Finset.prod_range_reflect (fun i => ((i.factorial : ℕ) : ℝ)) N
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution {N : ℕ} (s : Fin N → Bool) (lam : Fin N → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam) :
    Formalism.QuantumDeterminants.fdegHC lam ≤ dTau s lam * lamAbs lam ^ (nPlus s * nMinus s) := by
  classical
  have hanti := hlam.1
  have hL0 : 0 ≤ lamAbs lam := abs_param_sup_nonneg lam
  have hpos : ∀ a b : Fin N, a < b → 0 < lam a - lam b := fun a b h => sub_pos.2 (hanti h)
  have hrho : ∀ a b : Fin N, a < b → s a = s b → lam a - lam b ≤ (lam a + rhoN s a) - (lam b + rhoN s b) := by
    intro a b h hs
    have := rho_sub_eq_card_opposite s a b h hs
    have h0 : (0 : ℝ) ≤ ((univ.filter fun c : Fin N => a < c ∧ c < b ∧ s c ≠ s a).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hnum : (∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b), |lam a - lam b|) ≤
      (∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b ∧ s a = s b),
        ((lam a + rhoN s a) - (lam b + rhoN s b))) *
        lamAbs lam ^ (∑ a : Fin N, (univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun a _ => Finset.prod_nonneg fun b _ => abs_nonneg _) fun a _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.filter fun b : Fin N => a < b)
      (fun b => s a = s b), Finset.filter_filter, Finset.filter_filter]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun b _ => abs_nonneg _)
      (Finset.prod_nonneg fun b hb => ?_)
    · refine Finset.prod_le_prod (fun b _ => abs_nonneg _) fun b hb => ?_
      have h := (Finset.mem_filter.1 hb).2
      rw [abs_of_pos (hpos a b h.1)]
      exact hrho a b h.1 h.2
    · rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun b _ => abs_nonneg _) fun b hb => ?_
      have h := (Finset.mem_filter.1 hb).2
      rw [abs_of_pos (hpos a b h.1)]
      exact sub_le_lamAbs lam a b
    · have h := (Finset.mem_filter.1 hb).2
      have := hpos a b h.1
      have := hrho a b h.1 h.2
      linarith
  have hcount := ncPairs_card_le s
  have hpq : lamAbs lam ^ (∑ a : Fin N, (univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card) ≤
      lamAbs lam ^ (nPlus s * nMinus s) := by
    by_cases hN : 2 ≤ N
    · exact pow_le_pow_right₀ (lamAbs_ge_one lam hlam hN) hcount
    · have h0 : nPlus s * nMinus s = 0 := by
        by_contra hne
        have hP : 0 < nPlus s := Nat.pos_of_ne_zero fun h => hne (by simp [h])
        have hM : 0 < nMinus s := Nat.pos_of_ne_zero fun h => hne (by simp [h])
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hP
        obtain ⟨b, hb⟩ := Finset.card_pos.1 hM
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have hab : a ≠ b := fun h => by rw [h, hb'] at ha'; exact Bool.noConfusion ha'
        have := a.isLt
        have := b.isLt
        have : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      have h1 : (∑ a : Fin N, (univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card) = 0 := by
        omega
      rw [h0, h1]
  have hNpq : nPlus s + nMinus s = N := by
    unfold nPlus nMinus
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun a : Fin N => s a = true)
    simpa using this
  have hFF : 0 < facProd (nPlus s) * facProd (nMinus s) := mul_pos (factorial_product_pos _) (factorial_product_pos _)
  have hFle : facProd (nPlus s) * facProd (nMinus s) ≤ facProd N := by
    have := facProd_mul_le (nPlus s) (nMinus s)
    rwa [hNpq] at this
  have hSame : 0 ≤ ∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b ∧ s a = s b),
      ((lam a + rhoN s a) - (lam b + rhoN s b)) := by
    refine Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b hb => ?_
    have h := (Finset.mem_filter.1 hb).2
    have := hpos a b h.1
    have := hrho a b h.1 h.2
    linarith
  have hFN : 0 < facProd N := factorial_product_pos N
  unfold Formalism.QuantumDeterminants.fdegHC dTau
  rw [prod_sub_of_lt_eq_facProd]
  calc (∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b), |lam a - lam b|) / facProd N
      ≤ ((∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b ∧ s a = s b),
          ((lam a + rhoN s a) - (lam b + rhoN s b))) * lamAbs lam ^ (nPlus s * nMinus s)) / facProd N := by
        apply div_le_div_of_nonneg_right _ hFN.le
        exact hnum.trans (mul_le_mul_of_nonneg_left hpq hSame)
    _ ≤ ((∏ a : Fin N, ∏ b ∈ univ.filter (fun b : Fin N => a < b ∧ s a = s b),
          ((lam a + rhoN s a) - (lam b + rhoN s b))) * lamAbs lam ^ (nPlus s * nMinus s)) /
          (facProd (nPlus s) * facProd (nMinus s)) :=
        div_le_div_of_nonneg_left (mul_nonneg hSame (pow_nonneg hL0 _)) hFF hFle
    _ = _ := by ring
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
