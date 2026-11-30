-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinBound.harm_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:17:50.343054+00:00
-- url     : https://prove2.me/submissions/374cb694-8582-4a4e-8ae7-e8b22cfd88aa

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Theorems.hex_d2.hex_72.Thm_GlobalTheory_CompanionTheory_SpinBound_step_mono
import Theorems.hex_26.hex_d7.Thm_GlobalTheory_CompanionTheory_SpinBound_key_lev
import Theorems.hex_95.hex_3d.Thm_GlobalTheory_CompanionTheory_SpinBound_two_rhoU
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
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
import Theorems.hex_93.hex_10.Thm_GlobalTheory_CompanionTheory_LevelCompress_muQ_mem_harmSet
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_CompanionTheory_RealMult_Short_rho_anti
import Theorems.hex_bf.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_Short_rho_sub
import Theorems.hex_e1.hex_32.Thm_GlobalTheory_CompanionTheory_RealMult_Short_sign_antisymmetric_alt
import Theorems.hex_32.hex_85.Thm_GlobalTheory_CompanionTheory_RealMult_Short_sign_self_eq_zero
import Theorems.hex_29.hex_6b.Thm_GlobalTheory_CompanionTheory_RealMult_Short_sum_sign_eq_two_rho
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SpinBound
theorem _root_.solution (lam : Fin n → ℤ) (hlam : Antitone lam) (π : Equiv.Perm (Fin n))
    (hs : StrictAnti fun a => 2 * (lam a : ℝ) + 2 * rhoV n a + rhoV n (π a))
    (he : ∑ a, (lam a : ℝ) * rhoV n (π a) = ∑ a, (lam a : ℝ) * rhoV n a) :
    (fun a => 2 * (lam a : ℝ) + rhoV n a + rhoV n (π a)) ∈ harmSet lam := by
  have hX : Antitone fun a => (lam a : ℝ) := fun a b h => by
    show (lam b : ℝ) ≤ lam a
    exact_mod_cast hlam h
  have hmono : Monovary (fun a => (lam a : ℝ)) (rhoV n ∘ π) :=
    (Monovary.sum_mul_comp_perm_eq_sum_mul_iff (hX.monovary rho_anti.antitone)).1 he
  have hlt : ∀ a c : Fin n, lam c < lam a → π a < π c := by
    intro a c h
    by_contra hn
    have hne : π a ≠ π c := fun e => by
      have : a = c := π.injective e
      subst this
      exact lt_irrefl _ h
    have h1 : π c < π a := lt_of_le_of_ne (not_lt.1 hn) hne.symm
    have h2 : (lam a : ℝ) ≤ lam c := hmono (rho_anti h1)
    have h3 : lam a ≤ lam c := by exact_mod_cast h2
    omega
  set p : Fin n → ℕ := fun a => (π a : ℕ) with hp
  have hinj : Function.Injective p := fun a b h => π.injective (Fin.ext h)
  have hstep : ∀ a b : Fin n, (b : ℕ) = a + 1 → p a ≤ p b + 1 := by
    intro a b h
    have hab : a < b := by rw [Fin.lt_def]; omega
    rcases (hlam hab.le).lt_or_eq with h1 | h1
    · have := hlt a b h1
      rw [Fin.lt_def] at this
      simp only [hp]
      omega
    · have h2 := hs hab
      simp only [h1] at h2
      have h3 := rho_sub a b
      have h4 := rho_sub (π a) (π b)
      have h5 : ((b : ℕ) : ℝ) = (a : ℕ) + 1 := by exact_mod_cast h
      have h6 : ((π a : ℕ) : ℝ) < (π b : ℕ) + 2 := by linarith
      have h7 : (π a : ℕ) < (π b : ℕ) + 2 := by exact_mod_cast h6
      simp only [hp]
      omega
  set lev : Fin n → ℕ := fun a => (a : ℕ) + p a with hlev
  have hmon : Monotone lev := by
    intro a c hac
    have hac' : (a : ℕ) ≤ c := hac
    exact step_mono p hstep ((c : ℕ) - a) a c (by omega)
  have hL : ∀ a b : Fin n, a < b → lev a = lev b → lam a = lam b := by
    intro a b hab h
    rcases (hlam hab.le).lt_or_eq with h1 | h1
    · have h2 := hlt a b h1
      rw [Fin.lt_def] at h2 hab
      simp only [hlev, hp] at h
      omega
    · exact h1.symm
  have hIs : IsLev lam lev := by
    refine ⟨hmon, fun a b h => ?_⟩
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact hL a b h1 h
    · rw [h1]
    · exact (hL b a h1 h.symm).symm

  set F : Fin n → Fin n → ℝ := fun a b =>
    2 * ((if lev a < lev b then (1 : ℝ) else 0) - (if lev b < lev a then (1 : ℝ) else 0)) with hF
  have hFa : ∀ a b, F b a = -F a b := fun a b => by
    simp only [hF]
    ring
  have hpos : ∀ a b : Fin n, a < b → F a b = s0 a b + s0 (π a) (π b) := by
    intro a b hab
    have hne : π a ≠ π b := fun e => hab.ne (π.injective e)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have hlv : lev a < lev b := by
        have h2 : (π a : ℕ) < π b := h1
        have h3 : (a : ℕ) < b := hab
        simp only [hlev, hp]
        omega
      simp [hF, hlv, hlv.not_gt, s0, hab, h1]
      norm_num
    · have hab' : (a : ℕ) < b := hab
      have hlv : lev a = lev b :=
        key_lev p hinj hstep ((b : ℕ) - a - 1) a b (by omega) h1
      simp [hF, hlv, s0, hab, h1, asymm h1]
  have hall : ∀ a b : Fin n, F a b = s0 a b + s0 (π a) (π b) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · exact hpos a b h
    · subst h
      simp [hF, sign_self_eq_zero]
    · have := hpos b a h
      rw [hFa a b, sign_antisymmetric_alt a b, sign_antisymmetric_alt (π a) (π b)] at this
      linarith
  have hr : ∀ a, 2 * rhoU lev a = rhoV n a + rhoV n (π a) := by
    intro a
    have h1 : ∑ b, F a b = 2 * (2 * rhoU lev a) := by
      rw [two_rhoU, mul_sum]
    have h2 : ∑ b, F a b = 2 * rhoV n a + 2 * rhoV n (π a) := by
      simp only [hall, sum_add_distrib, sum_sign_eq_two_rho]
      rw [Equiv.sum_comp π (fun b => s0 (π a) b), sum_sign_eq_two_rho]
    linarith
  have e : (fun a => 2 * (lam a : ℝ) + rhoV n a + rhoV n (π a)) = muQ lam lev := by
    funext a
    simp only [muQ]
    rw [hr]
    ring
  rw [e]
  exact GlobalTheory.CompanionTheory.LevelCompress.muQ_mem_harmSet hIs
end GlobalTheory.CompanionTheory.SpinBound
