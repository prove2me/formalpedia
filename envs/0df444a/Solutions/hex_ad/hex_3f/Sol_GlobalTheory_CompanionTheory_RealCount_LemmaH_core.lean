-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:07:56.699627+00:00
-- url     : https://prove2.me/submissions/b095a00c-4f1f-4d01-90f1-51997f01ee98

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_dd.hex_af.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_two_sum_Ico
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_le_top
import Theorems.hex_3d.hex_bf.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_alg_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (n k : ℕ) (ν c : ℕ → ℝ)
    (hν : ∀ i j, i ≤ j → j < n → ν j ≤ ν i)
    (hc : ∀ i j, i ≤ j → j < n → c j ≤ c i)
    (hP : ∀ j, j ≤ n → ∑ i ∈ Finset.range j, ν i ≤ ∑ i ∈ Finset.range j, (c i - 4 * (i : ℝ)))
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n) (hk : I.card = k)
    (htop : ∀ a ∈ I, ∀ b, b < n → b ∉ I → ν b + b ≤ ν a + a) :
    ∑ i ∈ I, (ν i + (i : ℝ)) ≤ ∑ i ∈ Finset.range k, (c i - 4 * (i : ℝ) + (i : ℝ)) := by
  classical
  have hkn : k ≤ n := by
    have hsub : I ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (hI i hi)
    simpa [hk] using Finset.card_le_card hsub
  by_cases hEq : I = Finset.range k
  · rw [hEq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := hP k hkn
    linarith
  have hb : ∃ b, b < k ∧ b ∉ I := by
    by_contra hcon
    push_neg at hcon
    apply hEq
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact hcon i (Finset.mem_range.1 hi)
    · simp [hk]
  have ha : ∃ a ∈ I, k ≤ a := by
    by_contra hcon
    push_neg at hcon
    apply hEq
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_range.2 (hcon i hi)
    · simp [hk]
  obtain ⟨b, hbk, hbI⟩ := hb
  obtain ⟨a, haI, hka⟩ := ha
  obtain ⟨s, hsI, hlt, hsb⟩ : ∃ s, s ∉ I ∧ (∀ i, i < s → i ∈ I) ∧ s ≤ b := by
    have hex : ∃ b, b ∉ I := ⟨b, hbI⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_, Nat.find_min' hex hbI⟩
    have := Nat.find_min hex hi
    simpa using this
  obtain ⟨e, heI, hle⟩ : ∃ e, e ∈ I ∧ ∀ i ∈ I, i ≤ e :=
    ⟨I.max' ⟨a, haI⟩, Finset.max'_mem _ _, fun i hi => Finset.le_max' _ _ hi⟩
  have hae : a ≤ e := hle a haI
  have hen : e < n := hI e heI
  obtain ⟨r, hr⟩ : ∃ r, k = s + r := ⟨k - s, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, e + 1 = s + r + u := ⟨e + 1 - (s + r), by omega⟩
  have hr1 : 1 ≤ r := by omega
  have hu1 : 1 ≤ u := by omega
  subst hr
  have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ I, f i =
      ∑ i ∈ Finset.range s, f i + ∑ i ∈ I.filter (fun i => s ≤ i), f i := by
    intro f
    have hnot : I.filter (fun i => ¬ s ≤ i) = Finset.range s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, not_le]
      exact ⟨fun h => h.2, fun h => ⟨hlt i h, h⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => s ≤ i) f, hnot, add_comm]
  set A := I.filter (fun i => s ≤ i) with hA
  have hcardA : (A.card : ℝ) = r := by
    have h := hsplit (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, hk] at h
    push_cast at h
    linarith
  have hAsub : A ⊆ Finset.Ico s (s + r + u) := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    have := hle i hi'.1
    exact Finset.mem_Ico.2 ⟨hi'.2, by omega⟩
  set B := Finset.Ico s (s + r + u) \ A with hB
  have hD : ∀ f : ℕ → ℝ, ∑ i ∈ B, f i + ∑ i ∈ A, f i = ∑ i ∈ Finset.Ico s (s + r + u), f i :=
    fun f => Finset.sum_sdiff hAsub
  have hcardB : (B.card : ℝ) = u := by
    have h := hD (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h
    have h2 : ((s + r + u - s : ℕ) : ℝ) = r + u := by
      have : s + r + u - s = r + u := by omega
      rw [this]; push_cast; ring
    rw [h2, hcardA] at h
    linarith
  have hRpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hUpos : (0 : ℝ) < u := by exact_mod_cast hu1
  have he : (e : ℝ) = s + r + u - 1 := by
    have : ((e + 1 : ℕ) : ℝ) = ((s + r + u : ℕ) : ℝ) := by rw [hu]
    push_cast at this
    linarith

  have h1 : ∑ i ∈ A, ν i ≤ r * ν s := by
    have := Finset.sum_le_card_nsmul A ν (ν s) (fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      exact hν s i hi'.2 (hI i hi'.1))
    rwa [nsmul_eq_mul, hcardA] at this
  have hF := htop e heI s (by have := hle e heI; omega) hsI
  have h2 : (u : ℝ) * (ν s - ((r : ℝ) + u - 1)) ≤ ∑ i ∈ B, ν i := by
    have h := Finset.card_nsmul_le_sum B ν (ν e) (fun i hi => by
      have hi' := Finset.mem_Ico.1 (Finset.mem_sdiff.1 hi).1
      exact hν i e (by omega) hen)
    rw [nsmul_eq_mul, hcardB] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hUpos.le
    linarith
  have hsn : s ≤ n := by omega
  have htn : s + r + u ≤ n := by omega
  have hkn' : s + r ≤ n := by omega
  have hIco := Finset.sum_Ico_eq_sub ν (show s ≤ s + r + u by omega)
  have h3 : ∑ i ∈ Finset.range s, ν i + ∑ i ∈ A, ν i + ∑ i ∈ B, ν i ≤
      ∑ i ∈ Finset.range (s + r + u), (c i - 4 * (i : ℝ)) := by
    have := hP _ htn
    have h' := hD ν
    linarith
  have h4 := hP s hsn
  set M : ℕ → ℝ := fun i => c i - 4 * (i : ℝ) with hM
  have hL1 := Finset.sum_Ico_eq_sub M (show s ≤ s + r by omega)
  have hL2 := Finset.sum_Ico_eq_sub M (show s + r ≤ s + r + u by omega)
  have hG1 := Finset.sum_Ico_eq_sub (fun i : ℕ => (i : ℝ)) (show s ≤ s + r by omega)
  have t1 := two_sum_Ico s r
  have t2 := two_sum_Ico (s + r) u
  have t3 := sum_le_top A (s + r + u) (fun i hi => Finset.mem_Ico.1 (hAsub hi) |>.2)
  rw [hcardA] at t3
  push_cast at t2 t3
  have hE : ∑ i ∈ A, (i : ℝ) ≤ ∑ i ∈ Finset.Ico s (s + r), (i : ℝ) + r * u := by
    nlinarith [t1, t3]
  have hckn : s + r < n := by omega
  have hc1 : (r : ℝ) * c (s + r) ≤ ∑ i ∈ Finset.Ico s (s + r), c i := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico s (s + r)) c (c (s + r)) (fun i hi => by
      have hi' := Finset.mem_Ico.1 hi
      exact hc i (s + r) (by omega) hckn)
    simpa [nsmul_eq_mul, Nat.card_Ico] using h
  have hc2 : ∑ i ∈ Finset.Ico (s + r) (s + r + u), c i ≤ (u : ℝ) * c (s + r) := by
    have h := Finset.sum_le_card_nsmul (Finset.Ico (s + r) (s + r + u)) c (c (s + r)) (fun i hi => by
      have hi' := Finset.mem_Ico.1 hi
      exact hc (s + r) i hi'.1 (by omega))
    simpa [nsmul_eq_mul, Nat.card_Ico] using h
  have hM1 : ∑ i ∈ Finset.Ico s (s + r), M i =
      ∑ i ∈ Finset.Ico s (s + r), c i - 4 * ∑ i ∈ Finset.Ico s (s + r), (i : ℝ) := by
    simp only [hM, Finset.sum_sub_distrib, Finset.mul_sum]
  have hM2 : ∑ i ∈ Finset.Ico (s + r) (s + r + u), M i =
      ∑ i ∈ Finset.Ico (s + r) (s + r + u), c i - 4 * ∑ i ∈ Finset.Ico (s + r) (s + r + u), (i : ℝ) := by
    simp only [hM, Finset.sum_sub_distrib, Finset.mul_sum]
  have hC : (r : ℝ) * ∑ i ∈ Finset.Ico (s + r) (s + r + u), M i + 2 * r * u * (r + u) ≤
      (u : ℝ) * ∑ i ∈ Finset.Ico s (s + r), M i := by
    rw [hM1, hM2]
    have b1 := mul_le_mul_of_nonneg_left hc1 hUpos.le
    have b2 := mul_le_mul_of_nonneg_left hc2 hRpos.le
    nlinarith [b1, b2, t1, t2]
  have fin := alg_core r u (ν s) (∑ i ∈ Finset.range s, ν i) (∑ i ∈ A, ν i) (∑ i ∈ B, ν i)
    (∑ i ∈ Finset.range s, M i) (∑ i ∈ Finset.Ico s (s + r), M i)
    (∑ i ∈ Finset.Ico (s + r) (s + r + u), M i)
    (∑ i ∈ Finset.Ico s (s + r), (i : ℝ)) (∑ i ∈ A, (i : ℝ)) hRpos hUpos h1 h2
    (by rw [hL1, hL2]; linarith) h4 hE hC
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hL1] at fin
  rw [hG1] at fin
  linarith
end GlobalTheory.CompanionTheory.RealCount.LemmaH
