-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.dom_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:33:30.104064+00:00
-- url     : https://prove2.me/submissions/6fafb726-0345-4a15-9815-987245c0f568

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_85.hex_2a.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_abel_le
import Theorems.hex_e0.hex_28.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_cnt_le
import Theorems.hex_b2.hex_18.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_maj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (n : ℕ) (ν L : ℕ → ℝ) (C : ℝ) (hν : ∀ i, i + 1 < n → ν (i + 1) ≤ ν i)
    (hL : ∀ i, i + 1 < n → L (i + 1) ≤ L i)
    (hP : ∀ j, j ≤ n → ∑ i ∈ Finset.range j, ν i ≤ ∑ i ∈ Finset.range j, (L i + C - 2 * (i : ℝ)))
    (hT : ∑ i ∈ Finset.range n, ν i = ∑ i ∈ Finset.range n, (L i + C - 2 * (i : ℝ)))
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n) :
    ∑ i ∈ I, (ν i + (i : ℝ)) ≤ ∑ i ∈ Finset.range I.card, (L i + C - 2 * (i : ℝ) + (i : ℝ)) := by
  classical
  obtain ⟨c, c0, c1, c2, c3, c4, c5⟩ := maj I n n 0 (by omega)
  simp only [← Finset.range_eq_Ico] at c2 c3 c5
  have hfil : ∀ j, j ≤ n → ∑ i ∈ Finset.range j, (if i ∈ I then (1 : ℝ) else 0) = cnt I 0 j := by
    intro j _
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, cnt]
    congr 2
    ext a
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, Nat.zero_le _, h1⟩
    · rintro ⟨h1, _, h2⟩
      exact ⟨h2, h1⟩
  have hsub : I ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (hI i hi)
  have hfilI : I.filter (fun a => 0 ≤ a ∧ a < n) = I := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, hI a h⟩⟩
  have hcard : cnt I 0 n = I.card := by rw [cnt, hfilI]
  rw [hfilI, hcard] at c5
  rw [hcard] at c3
  set k := I.card with hk
  have hkn : k ≤ n := by simpa using Finset.card_le_card hsub
  have hc1 : ∀ a, a < n → c a ≤ 1 := by
    intro a ha
    refine c4 1 (fun j h1 h2 => ?_) a (Nat.zero_le _) ha
    have := cnt_le I (Nat.zero_le j)
    have h3 : (cnt I 0 j : ℝ) ≤ j := by exact_mod_cast (by omega : cnt I 0 j ≤ j)
    simpa using h3

  have a1 := abel_le n ν (fun i => if i ∈ I then 1 else 0) c hν
    (fun j hj => by
      rw [hfil j hj]
      exact c2 j (Nat.zero_le _) hj)
    (by rw [hfil n le_rfl, hcard, c3])
  have a2 := abel_le n c ν (fun i => L i + C - 2 * (i : ℝ))
    (fun i hi => c1 i (i + 1) (Nat.zero_le _) (by omega) hi) hP hT
  have hv : ∀ j, ∑ i ∈ Finset.range j, (if i < k then (1 : ℝ) else 0) = min j k := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range j).filter (fun i => i < k) = Finset.range (min j k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  have a3 := abel_le n L c (fun i => if i < k then 1 else 0) hL
    (fun j hj => by
      rw [hv j, Nat.cast_min]
      refine le_min ?_ ?_
      · have := Finset.sum_le_card_nsmul (Finset.range j) c 1
          (fun i hi => hc1 i (by have := Finset.mem_range.1 hi; omega))
        simpa using this
      · rw [← c3]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
          (fun i hi _ => c0 i (Nat.zero_le _) (Finset.mem_range.1 hi)))
    (by rw [hv n, c3, min_eq_right hkn])
  have e1 : ∑ i ∈ Finset.range n, ν i * (if i ∈ I then (1 : ℝ) else 0) = ∑ i ∈ I, ν i := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  have e2 : ∑ i ∈ Finset.range n, L i * (if i < k then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range k, L i := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have e3 : ∑ i ∈ Finset.range n, c i * (L i + C - 2 * (i : ℝ)) =
      ∑ i ∈ Finset.range n, L i * c i + C * k - 2 * ∑ i ∈ Finset.range n, (i : ℝ) * c i := by
    rw [← c3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : ∑ i ∈ Finset.range n, ν i * c i = ∑ i ∈ Finset.range n, c i * ν i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e5 : ∑ i ∈ Finset.range k, (L i + C - 2 * (i : ℝ) + (i : ℝ)) =
      ∑ i ∈ Finset.range k, L i + C * k - ∑ i ∈ Finset.range k, (0 + (i : ℝ)) := by
    have : C * k = ∑ i ∈ Finset.range k, C := by simp [mul_comm]
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at a1
  rw [e2] at a3
  rw [e3] at a2
  rw [e4] at a1
  rw [Finset.sum_add_distrib, e5]
  push_cast at c5
  linarith
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
