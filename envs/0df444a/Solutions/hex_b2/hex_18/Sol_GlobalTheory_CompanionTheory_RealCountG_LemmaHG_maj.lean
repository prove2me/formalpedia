-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.maj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:19.952434+00:00
-- url     : https://prove2.me/submissions/fc12f137-7fc2-4077-b2f3-3c0864322100

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_d9.hex_fc.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_cnt_add
import Theorems.hex_e0.hex_28.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_cnt_le
import Theorems.hex_91.hex_39.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_piece_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dd.hex_af.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_two_sum_Ico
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
theorem _root_.solution (S : Finset ℕ) (n : ℕ) : ∀ m p, p + m = n → ∃ c : ℕ → ℝ,
    (∀ a, p ≤ a → a < n → 0 ≤ c a) ∧
    (∀ a b, p ≤ a → a ≤ b → b < n → c b ≤ c a) ∧
    (∀ j, p ≤ j → j ≤ n → (cnt S p j : ℝ) ≤ ∑ i ∈ Finset.Ico p j, c i) ∧
    (∑ i ∈ Finset.Ico p n, c i = cnt S p n) ∧
    (∀ f : ℝ, (∀ j, p < j → j ≤ n → (cnt S p j : ℝ) ≤ f * ((j : ℝ) - p)) → ∀ a, p ≤ a → a < n → c a ≤ f) ∧
    (∑ a ∈ S.filter (fun a => p ≤ a ∧ a < n), (a : ℝ) + ∑ i ∈ Finset.range (cnt S p n), ((p : ℝ) + i) ≤
      2 * ∑ i ∈ Finset.Ico p n, (i : ℝ) * c i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hpm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hpn : p = n := by omega
    subst hpn
    have hemp : S.filter (fun a => p ≤ a ∧ a < p) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      omega
    refine ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, ?_, ?_, ?_, ?_⟩
    · intro j h1 h2
      have : j = p := by omega
      subst this
      simp [cnt, hemp]
    · simp [cnt, hemp]
    · intro f _ a h1 h2
      omega
    · simp [cnt, hemp]

  have hne : (Finset.Ioc p n).Nonempty := ⟨n, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.Ioc p n)
    (fun j => (cnt S p j : ℝ) / ((j : ℝ) - p)) hne
  obtain ⟨hpq, hqn⟩ := Finset.mem_Ioc.1 hq
  have hd : (0 : ℝ) < (q : ℝ) - p := by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  set f0 : ℝ := (cnt S p q : ℝ) / ((q : ℝ) - p) with hf0
  have hf0n : 0 ≤ f0 := div_nonneg (Nat.cast_nonneg _) hd.le
  have hf0q : f0 * ((q : ℝ) - p) = cnt S p q := div_mul_cancel₀ _ hd.ne'
  have hslope : ∀ j, p < j → j ≤ n → (cnt S p j : ℝ) ≤ f0 * ((j : ℝ) - p) := by
    intro j h1 h2
    have hdj : (0 : ℝ) < (j : ℝ) - p := by
      have : (p : ℝ) < j := by exact_mod_cast h1
      linarith
    have := hmax j (Finset.mem_Ioc.2 ⟨h1, h2⟩)
    exact (div_le_iff₀ hdj).1 this
  obtain ⟨c', i0, i1, i2, i3, i4, i5⟩ := ih (n - q) (by omega) q (by omega)
  have hcq : ∀ j, q ≤ j → (cnt S p j : ℝ) = cnt S p q + cnt S q j := by
    intro j hj
    rw [← cnt_add S hpq.le hj]
    push_cast
    ring
  have hrest : ∀ a, q ≤ a → a < n → c' a ≤ f0 := by
    refine i4 f0 fun j h1 h2 => ?_
    have h3 := hslope j (by omega) h2
    rw [hcq j h1.le, ← hf0q] at h3
    linarith
  have hc0 : ∀ i ∈ Finset.Ico p q, (if i < q then f0 else c' i) = f0 := fun i hi =>
    if_pos (Finset.mem_Ico.1 hi).2
  have hc1 : ∀ i ∈ Finset.Ico q n, (if i < q then f0 else c' i) = c' i := fun i hi =>
    if_neg (by have := (Finset.mem_Ico.1 hi).1; omega)
  have hsplit : ∀ (g : ℕ → ℝ) j, q ≤ j → ∑ i ∈ Finset.Ico p j, g i =
      ∑ i ∈ Finset.Ico p q, g i + ∑ i ∈ Finset.Ico q j, g i := fun g j hj =>
    (Finset.sum_Ico_consecutive g hpq.le hj).symm
  have hsum0 : ∀ j, p ≤ j → j ≤ q → ∑ i ∈ Finset.Ico p j, (if i < q then f0 else c' i) =
      f0 * ((j : ℝ) - p) := by
    intro j h1 h2
    rw [Finset.sum_congr rfl (fun i hi => if_pos (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 h2))]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub h1]
    ring
  have hsum1 : ∀ j, q ≤ j → j ≤ n → ∑ i ∈ Finset.Ico q j, (if i < q then f0 else c' i) =
      ∑ i ∈ Finset.Ico q j, c' i := by
    intro j h1 h2
    exact Finset.sum_congr rfl fun i hi => if_neg (by have := (Finset.mem_Ico.1 hi).1; omega)
  refine ⟨fun a => if a < q then f0 else c' a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h1 h2
    by_cases h : a < q
    · simpa only [if_pos h] using hf0n
    · simpa only [if_neg h] using i0 a (by omega) h2
  · intro a b h1 h2 h3
    by_cases ha : a < q
    · by_cases hb : b < q
      · simp only [if_pos ha, if_pos hb, le_refl]
      · simp only [if_pos ha, if_neg hb]
        exact hrest b (by omega) h3
    · have hb : ¬ b < q := by omega
      simp only [if_neg ha, if_neg hb]
      exact i1 a b (by omega) h2 h3
  · intro j h1 h2
    by_cases hj : j ≤ q
    · rw [hsum0 j h1 hj]
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · have : cnt S p p = 0 := by
          have := cnt_le S (le_refl p)
          omega
        simp [this]
      · exact hslope j h3 h2
    · have hj' : q ≤ j := by omega
      rw [hsplit _ j hj', hsum0 q hpq.le le_rfl, hsum1 j hj' h2, hcq j hj', hf0q]
      have := i2 j hj' h2
      linarith
  · rw [hsplit _ n hqn, hsum0 q hpq.le le_rfl, hsum1 n hqn le_rfl, hcq n hqn, hf0q, i3]
  · intro f hf a h1 h2
    have hfq : f0 ≤ f := by
      have := hf q hpq hqn
      exact (div_le_iff₀ hd).2 this
    by_cases h : a < q
    · simpa only [if_pos h] using hfq
    · simpa only [if_neg h] using (hrest a (by omega) h2).trans hfq
  ·
    set A := S.filter (fun a => p ≤ a ∧ a < q) with hA
    set B := S.filter (fun a => q ≤ a ∧ a < n) with hB
    have hAB : S.filter (fun a => p ≤ a ∧ a < n) = A ∪ B := by
      ext a
      simp only [hA, hB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩
        by_cases hq' : a < q
        · exact Or.inl ⟨h, h1, hq'⟩
        · exact Or.inr ⟨h, by omega, h2⟩
      · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
        · exact ⟨h, h1, by omega⟩
        · exact ⟨h, by omega, h2⟩
    have hdis : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have := (Finset.mem_filter.1 ha).2
      have := (Finset.mem_filter.1 hb).2
      omega
    have hcA : A.card = cnt S p q := rfl
    have hcn : cnt S p n = cnt S p q + cnt S q n := (cnt_add S hpq.le hqn).symm
    have hcle := cnt_le S hpq.le
    have hp := piece_le A p q (fun a ha => (Finset.mem_filter.1 ha).2.2)
    rw [hcA] at hp
    rw [hAB, Finset.sum_union hdis, hcn, Finset.sum_range_add]
    have hsh : ∑ i ∈ Finset.range (cnt S q n), ((p : ℝ) + ((cnt S p q + i : ℕ) : ℝ)) ≤
        ∑ i ∈ Finset.range (cnt S q n), ((q : ℝ) + i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : ((cnt S p q + p : ℕ) : ℝ) ≤ q := by exact_mod_cast hcle
      push_cast at this ⊢
      linarith
    have hI : 2 * ∑ i ∈ Finset.Ico p q, (i : ℝ) * (if i < q then f0 else c' i) =
        (cnt S p q : ℝ) * ((p : ℝ) + q - 1) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hc0 i hi]), ← Finset.sum_mul]
      obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
      have h2 := two_sum_Ico p d
      rw [← hf0q]
      push_cast at h2 ⊢
      nlinarith [h2]
    have hJ : ∑ i ∈ Finset.Ico q n, (i : ℝ) * (if i < q then f0 else c' i) =
        ∑ i ∈ Finset.Ico q n, (i : ℝ) * c' i :=
      Finset.sum_congr rfl fun i hi => by rw [hc1 i hi]
    rw [hsplit _ n hqn, mul_add, hI, hJ]
    linarith
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
