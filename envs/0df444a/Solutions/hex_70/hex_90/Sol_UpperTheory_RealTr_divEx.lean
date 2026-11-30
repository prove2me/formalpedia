-- Prove2me | solution 1 for UpperTheory.RealTr.divEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:57.909137+00:00
-- url     : https://prove2.me/submissions/8b65c225-83bb-4039-9898-0d328a3bf9c5

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_37.hex_04.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RhoStrict
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_6d.hex_95.Thm_UpperTheory_RealTr_cfBasic
import Theorems.hex_cb.hex_8e.Thm_UpperTheory_RealTr_rearr
import Theorems.hex_7b.hex_d0.Thm_UpperTheory_RealTr_sig_coe
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
attribute [local simp] UpperTheory.RealTr.sig_coe


section
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
private theorem dM_nonneg {n : ℕ} (x : Wt n) : 0 ≤ dM x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
private theorem dM_perm {n : ℕ} (x : Wt n) (w : Equiv.Perm (Fin n)) : dM (x ∘ w) = dM x := by
  unfold dM
  calc ∑ a, ∑ b, ((x ∘ w) a - (x ∘ w) b) ^ 2 = ∑ a, ∑ b, (x (w a) - x b) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Equiv.sum_comp w (fun b => (x (w a) - x b) ^ 2)
    _ = ∑ a, ∑ b, (x a - x b) ^ 2 := Equiv.sum_comp w (fun a => ∑ b, (x a - x b) ^ 2)
private theorem dM_eq {n : ℕ} (x : Wt n) :
    dM x = 2 * n * ∑ a, x a ^ 2 - 2 * (∑ a, x a) ^ 2 := by
  have h : ∀ a, ∑ b, (x a - x b) ^ 2 = n * x a ^ 2 - 2 * x a * (∑ b, x b) + ∑ b, x b ^ 2 := by
    intro a
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold dM
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
private theorem dM_nat {n : ℕ} (x : Wt n) (h : ∀ a b, ∃ m : ℤ, x a - x b = m) :
    ∃ k : ℕ, dM x = k := by
  choose m hm using h
  have h1 : dM x = ((∑ a, ∑ b, (m a b) ^ 2 : ℤ) : ℝ) := by
    simp [dM, hm]
  have h0 : 0 ≤ ∑ a, ∑ b, (m a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨k, by rw [h1, hk]; simp⟩
private theorem dom_int {n : ℕ} {x : Wt n} (h : Dom x) (a b : Fin n) :
    ∃ m : ℤ, x a - x b = m := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨m, hm⟩ := h a b hab
    exact ⟨m, by simp [hm]⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨m, hm⟩ := h b a hab
    exact ⟨-m, by push_cast; linarith⟩
private theorem sum_swap {n : ℕ} (r u : Wt n) {a b : Fin n} (hab : a ≠ b) :
    ∑ i, r i * u (Equiv.swap a b i) = ∑ i, r i * u i + (r a - r b) * (u b - u a) := by
  have h : ∑ i, (r i * u (Equiv.swap a b i) - r i * u i) = (r a - r b) * (u b - u a) := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b})]
    · rw [Finset.sum_pair hab]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]
  rw [Finset.sum_sub_distrib] at h
  linarith
private theorem rho_strict {n : ℕ} {κ : Wt n} (hκ : Antitone κ) (w : Equiv.Perm (Fin n))
    (hne : κ ∘ w ≠ κ) : ∑ a, rhoV n a * (κ ∘ w) a < ∑ a, rhoV n a * κ a := by
  obtain ⟨hre, hdom, hanti, -, -, -⟩ := rearr n
  have hex : ∃ a b, a < b ∧ (κ ∘ w) a < (κ ∘ w) b := by
    by_contra hcon
    push_neg at hcon
    have hu : Antitone (κ ∘ w) := by
      intro a b hab
      rcases hab.lt_or_eq with h | rfl
      · exact hcon a b h
      · exact le_rfl
    apply hne
    have h1 := (hdom (κ ∘ w)).2.2.1 hu
    have h2 := (hdom κ).2.2.2.1 w
    have h3 := (hdom κ).2.2.1 hκ
    rw [← h1, h2, h3]
  obtain ⟨a, b, hab, hlt⟩ := hex
  have h1 := (hre (rhoV n) κ hanti.antitone hκ (w * Equiv.swap a b)).1
  have h2 := sum_swap (rhoV n) (κ ∘ w) hab.ne
  have h3 : ∑ i, rhoV n i * (κ ∘ w) (Equiv.swap a b i) = ∑ i, rhoV n i * κ ((w * Equiv.swap a b) i) := rfl
  have h4 : 0 < (rhoV n a - rhoV n b) * ((κ ∘ w) b - (κ ∘ w) a) :=
    mul_pos (sub_pos.2 (hanti hab)) (sub_pos.2 hlt)
  linarith
private theorem dM_lt {n : ℕ} {κ : Wt n} (hκ : Antitone κ) (w : Equiv.Perm (Fin n))
    (hne : κ ∘ w ≠ κ) : dM (κ ∘ w + rhoV n) < dM (κ + rhoV n) := by
  have hs := rho_strict hκ w hne
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hs
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ∑ a, (κ ∘ w) a = ∑ a, κ a := Equiv.sum_comp w κ
  have e2 : ∑ a, (κ ∘ w) a ^ 2 = ∑ a, κ a ^ 2 := Equiv.sum_comp w (fun a => κ a ^ 2)
  have q : ∀ u : Wt n, ∑ a, (u + rhoV n) a ^ 2 =
      ∑ a, u a ^ 2 + 2 * ∑ a, rhoV n a * u a + ∑ a, rhoV n a ^ 2 := by
    intro u
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have l : ∀ u : Wt n, ∑ a, (u + rhoV n) a = ∑ a, u a + ∑ a, rhoV n a := by
    intro u
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [dM_eq, dM_eq, q, q, l, l, e1, e2]
  have := mul_lt_mul_of_pos_left hs hnR
  nlinarith
private theorem dom_sub {n : ℕ} {x : Wt n} (hx : StrictAnti x)
    (hi : ∀ a b, ∃ m : ℤ, x a - x b = m) : Dom (x - rhoV n) := by
  have key : ∀ (d a : ℕ) (h : a + d < n),
      (d : ℝ) ≤ x ⟨a, by omega⟩ - x ⟨a + d, h⟩ := by
    intro d
    induction d with
    | zero => intro a h; simp
    | succ d ih =>
      intro a h
      have h1 := ih a (by omega)
      have h2 : x ⟨a + d + 1, h⟩ < x ⟨a + d, by omega⟩ := hx (by simp [Fin.lt_def])
      obtain ⟨m, hm⟩ := hi ⟨a + d, by omega⟩ ⟨a + d + 1, h⟩
      have h3 : (0 : ℝ) < m := by rw [← hm]; linarith
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast h3 : (0 : ℤ) < m)
      have h5 : x ⟨a + (d + 1), h⟩ = x ⟨a + d + 1, h⟩ := rfl
      push_cast
      rw [h5]
      linarith
  intro a b hab
  obtain ⟨m, hm⟩ := hi a b
  have hd : a.val + (b.val - a.val) < n := by have := b.2; have := Fin.lt_def.1 hab; omega
  have h1 := key (b.val - a.val) a.val hd
  have h2 : (⟨a.val + (b.val - a.val), hd⟩ : Fin n) = b := by
    ext; have := Fin.lt_def.1 hab; simp; omega
  rw [h2] at h1
  have h3 : (((b.val - a.val : ℕ) : ℤ) : ℝ) ≤ m := by
    rw [← hm]; simpa using h1
  have h4 : ((b.val - a.val : ℕ) : ℤ) ≤ m := by exact_mod_cast h3
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h4)
  refine ⟨t, ?_⟩
  have h5 : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - a.val := by
    rw [Nat.cast_sub (Fin.lt_def.1 hab).le]
  have h6 : (t : ℝ) = (m : ℝ) - ((b.val - a.val : ℕ) : ℝ) := by
    have : ((t : ℤ) : ℝ) = ((m - ((b.val - a.val : ℕ) : ℤ) : ℤ) : ℝ) := by rw [ht]
    simpa using this
  simp only [Pi.sub_apply, rhoV]
  rw [h6, h5, ← hm]
  ring
private theorem cf_ex {n : ℕ} (x y : Wt n) : cf (ex y) x = if y = x then 1 else 0 := by
  simp [cf, ex, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
private theorem cf_zero {n : ℕ} (x : Wt n) : cf (0 : FR n) x = 0 := by
  simp [cf]
private theorem cf_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → FR n) (x : Wt n) :
    cf (∑ i ∈ s, f i) x = ∑ i ∈ s, cf (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ((cfBasic n).2.2.2.1 _ _ 0 x).1, ih]
private theorem sym_zero {n : ℕ} : Sym (0 : FR n) := fun _ x => by rw [cf_zero, cf_zero]
private theorem sym_add {n : ℕ} {f g : FR n} (hf : Sym f) (hg : Sym g) : Sym (f + g) := fun w x => by
  rw [((cfBasic n).2.2.2.1 f g 0 _).1, ((cfBasic n).2.2.2.1 f g 0 x).1, hf, hg]
private theorem sym_smul {n : ℕ} {f : FR n} (c : ℂ) (hf : Sym f) : Sym (c • f) := fun w x => by
  rw [((cfBasic n).2.2.2.1 f f c _).2, ((cfBasic n).2.2.2.1 f f c x).2, hf]
private theorem sym_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → FR n) (h : ∀ i ∈ s, Sym (f i)) :
    Sym (∑ i ∈ s, f i) := fun w x => by
  rw [cf_sum, cf_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi w x
private theorem sym_orbit {n : ℕ} (κ : Wt n) : Sym (∑ w : Equiv.Perm (Fin n), ex (κ ∘ w)) := by
  classical
  intro v x
  rw [cf_sum, cf_sum]
  simp only [cf_ex]
  rw [← Equiv.sum_comp (Equiv.mulRight v⁻¹) (fun w : Equiv.Perm (Fin n) => if κ ∘ w = x then (1 : ℂ) else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (κ ∘ w = x ∘ v) ↔ (κ ∘ (Equiv.mulRight v⁻¹ w) = x) := by
    constructor
    · intro h
      funext b
      have := congrFun h (v⁻¹ b)
      simpa using this
    · intro h
      funext a
      have := congrFun h (v a)
      simpa using this
  simp only [this]
private theorem alt_orbit {n : ℕ} (κ : Wt n) :
    alt (rhoV n) * ∑ w : Equiv.Perm (Fin n), ex (κ ∘ w) =
      ∑ w : Equiv.Perm (Fin n), alt (κ ∘ w + rhoV n) := by
  have hadd := (cfBasic n).1
  calc alt (rhoV n) * ∑ w : Equiv.Perm (Fin n), ex (κ ∘ w)
      = ∑ v : Equiv.Perm (Fin n), ∑ w : Equiv.Perm (Fin n),
          sg v • (ex (rhoV n ∘ v) * ex (κ ∘ w)) := by
        simp only [alt, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ v : Equiv.Perm (Fin n), ∑ w : Equiv.Perm (Fin n),
          sg v • (ex (rhoV n ∘ v) * ex (κ ∘ (w * v : Equiv.Perm (Fin n)))) :=
        Finset.sum_congr rfl fun v _ => (Equiv.sum_comp (Equiv.mulRight v)
          (fun w : Equiv.Perm (Fin n) => sg v • (ex (rhoV n ∘ v) * ex (κ ∘ w)))).symm
    _ = ∑ w : Equiv.Perm (Fin n), alt (κ ∘ w + rhoV n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [alt]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hadd]
        congr 2
        ext a
        simp [add_comm]
private theorem sg_sq {n : ℕ} (u : Equiv.Perm (Fin n)) : sg u * sg u = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h | h <;> simp [h]
private theorem step {n N : ℕ}
    (ih : ∀ κ : Wt n, Dom κ → dM (κ + rhoV n) < N →
      ∃ χ : FR n, Sym χ ∧ alt (rhoV n) * χ = alt (κ + rhoV n))
    (z : Wt n) (hi : ∀ a b, ∃ m : ℤ, z a - z b = m) (hz : dM z < N) :
    ∃ χ : FR n, Sym χ ∧ alt (rhoV n) * χ = alt z := by
  by_cases hinj : Function.Injective z
  · obtain ⟨-, hdom, -, -, -, -⟩ := rearr n
    obtain ⟨han, ⟨u, hu⟩, -⟩ := hdom z
    have hs : StrictAnti (domC z) :=
      han.strictAnti_of_injective (by rw [hu]; exact hinj.comp u.injective)
    have hi' : ∀ a b, ∃ m : ℤ, domC z a - domC z b = m := by
      intro a b
      rw [hu]
      exact hi _ _
    have hD := dom_sub hs hi'
    have hlt : dM (domC z - rhoV n + rhoV n) < N := by
      rw [sub_add_cancel, hu, dM_perm]
      exact hz
    obtain ⟨χ, hS, hχ⟩ := ih _ hD hlt
    rw [sub_add_cancel, hu, (cfBasic n).2.2.2.2.2.2.2.1 z u] at hχ
    refine ⟨sg u • χ, sym_smul _ hS, ?_⟩
    rw [mul_smul_comm, hχ, smul_smul, sg_sq, one_smul]
  · refine ⟨0, sym_zero, ?_⟩
    rw [mul_zero, (cfBasic n).2.2.2.2.2.2.2.2.2.2.2.2 z hinj]
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ (n : ℕ) (κ : Wt n), Dom κ → ∃ χ : FR n, Sym χ ∧ alt (rhoV n) * χ = alt (κ + rhoV n) := by
  classical
  intro n
  obtain ⟨-, -, -, hDρ, hDD, -⟩ := rearr n
  have hint : ∀ κ : Wt n, Dom κ → ∀ (w : Equiv.Perm (Fin n)) a b,
      ∃ m : ℤ, (κ ∘ w + rhoV n) a - (κ ∘ w + rhoV n) b = m := by
    intro κ hκ w a b
    obtain ⟨m, hm⟩ := dom_int hκ (w a) (w b)
    obtain ⟨m', hm'⟩ := dom_int hDρ a b
    refine ⟨m + m', ?_⟩
    simp only [Pi.add_apply, Function.comp]
    push_cast
    linarith
  have main : ∀ N : ℕ, ∀ κ : Wt n, Dom κ → dM (κ + rhoV n) < N →
      ∃ χ : FR n, Sym χ ∧ alt (rhoV n) * χ = alt (κ + rhoV n) := by
    intro N
    induction N with
    | zero =>
      intro κ _ h
      exact absurd h (by simpa using dM_nonneg _)
    | succ N ih =>
      intro κ hκ hlt
      have hanti := (hDD κ hκ).1
      obtain ⟨k, hk⟩ := dM_nat (κ ∘ (1 : Equiv.Perm (Fin n)) + rhoV n) (hint κ hκ 1)
      have hk' : dM (κ + rhoV n) = k := hk
      have hterm : ∀ w : Equiv.Perm (Fin n), κ ∘ w ≠ κ →
          ∃ χ : FR n, Sym χ ∧ alt (rhoV n) * χ = alt (κ ∘ w + rhoV n) := by
        intro w hw
        refine step ih _ (hint κ hκ w) ?_
        obtain ⟨k', hk''⟩ := dM_nat _ (hint κ hκ w)
        have h1 := dM_lt hanti w hw
        rw [hk'', hk'] at h1
        rw [hk'] at hlt
        rw [hk'']
        have h2 : k' < k := by exact_mod_cast h1
        have h3 : k < N + 1 := by exact_mod_cast hlt
        exact_mod_cast (by omega : k' < N)
      choose! χ hχS hχ using hterm
      set S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun w => κ ∘ w = κ) with hS
      have hc : ((S.card : ℂ)) ≠ 0 := by
        have : 0 < S.card := Finset.card_pos.2 ⟨1, by simp [hS]⟩
        exact_mod_cast this.ne'
      set T : FR n := ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ¬ κ ∘ w = κ), χ w with hT
      refine ⟨(S.card : ℂ)⁻¹ • ((∑ w : Equiv.Perm (Fin n), ex (κ ∘ w)) + (-1 : ℂ) • T),
        sym_smul _ (sym_add (sym_orbit κ) (sym_smul _ (sym_sum _ _ fun w hw => hχS w (by simpa using hw)))), ?_⟩
      have e1 : alt (rhoV n) * T =
          ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ¬ κ ∘ w = κ), alt (κ ∘ w + rhoV n) := by
        rw [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw => hχ w (by simpa using hw)
      have e2 : ∑ w ∈ S, alt (κ ∘ w + rhoV n) = (S.card : ℂ) • alt (κ + rhoV n) := by
        have : ∀ w ∈ S, alt (κ ∘ w + rhoV n) = alt (κ + rhoV n) := fun w hw => by
          rw [(Finset.mem_filter.1 hw).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      have e3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Equiv.Perm (Fin n) => κ ∘ w = κ)
        (fun w => alt (κ ∘ w + rhoV n))
      rw [mul_smul_comm, mul_add, mul_smul_comm, alt_orbit, e1, ← e3, ← hS, e2]
      simp [smul_smul, hc]
  intro κ hκ
  obtain ⟨k, hk⟩ := dM_nat (κ ∘ (1 : Equiv.Perm (Fin n)) + rhoV n) (hint κ hκ 1)
  have hk' : dM (κ + rhoV n) = k := hk
  exact main (k + 1) κ hκ (by rw [hk']; exact_mod_cast Nat.lt_succ_self k)
end UpperTheory.RealTr
