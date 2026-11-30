-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinBound.spin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:48.893977+00:00
-- url     : https://prove2.me/submissions/cb278f75-2808-4241-aefa-d5eef1d4711d

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Theorems.hex_14.hex_00.Thm_GlobalTheory_CompanionTheory_SpinBound_nsq_dot
import Theorems.hex_3d.hex_31.Thm_GlobalTheory_CompanionTheory_SpinBound_supp_perm
import Theorems.hex_64.hex_61.Thm_GlobalTheory_CompanionTheory_SpinBound_dot_antitone
import Theorems.hex_47.hex_16.Thm_GlobalTheory_CompanionTheory_SpinBound_dot_self_le
import Theorems.hex_6d.hex_50.Thm_GlobalTheory_CompanionTheory_SpinBound_exists_spin
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_CompanionTheory_SpinBound_harm_of_eq
import Theorems.hex_2f.hex_c9.Thm_GlobalTheory_CompanionTheory_SpinBound_top_form
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_add
import Theorems.hex_87.hex_c7.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_smul
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_sub
import Theorems.hex_da.hex_b7.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dR_add
import Theorems.hex_84.hex_b9.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dR_smul
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dR_sub
import Theorems.hex_ca.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_comm
import Theorems.hex_eb.hex_11.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_perm
import Theorems.hex_69.hex_4b.Thm_GlobalTheory_CompanionTheory_RealMult_Short_rearr
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_CompanionTheory_RealMult_Short_rho_anti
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
theorem _root_.solution (lam : Fin n → ℤ) (hlam : Antitone lam) {ν : Fin n → ℝ} (h : ν ∈ topTypes lam) :
    spinSq ν ≤ LSq lam ∧ (spinSq ν = LSq lam → ν ∈ harmSet lam) := by
  obtain ⟨η, hη, rfl, hst⟩ := top_form lam hlam h
  obtain ⟨π, hπ⟩ := exists_spin ((fun a => 2 * (lam a : ℝ) + rhoV n a) + η)
  set X : Fin n → ℝ := fun a => (lam a : ℝ) with hXd
  set r : Fin n → ℝ := rhoV n ∘ π with hr
  have hXA : Antitone X := fun a b hab => by
    show (lam b : ℝ) ≤ lam a
    exact_mod_cast hlam hab
  have e1 : (fun a => 2 * (lam a : ℝ) + rhoV n a) + η - rhoV n + r = (2 : ℝ) • X + η + r := by
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hXd]
    ring
  have e2 : LSq lam = dot ((2 : ℝ) • X + (2 : ℝ) • rhoV n) ((2 : ℝ) • X + (2 : ℝ) • rhoV n) := by
    unfold LSq
    rw [nsq_dot]
    congr 1 <;>
    · funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hXd]
      ring
  have f1 := dot_self_le η hη
  have f2 : dot r r = dot (rhoV n) (rhoV n) := d_perm _ _ π
  have f3 : dot η X ≤ dot X (rhoV n) := by
    rw [dot_antitone X hXA]
    exact hη X
  have f4 : dot X r ≤ dot X (rhoV n) := rearr X hXA π
  have f5 : dot η r ≤ dot (rhoV n) (rhoV n) := by
    rw [dot_antitone _ rho_anti.antitone, ← supp_perm (rhoV n) π]
    exact hη r
  rw [hπ, e1, e2]
  simp only [dL_add, dR_add, dL_smul, dR_smul]
  rw [d_comm r X, d_comm r η, d_comm η X, d_comm (rhoV n) X] at *
  constructor
  · linarith
  · intro heq
    have t1 : dot η η = dot (rhoV n) (rhoV n) := by linarith
    have t4 : dot X r = dot X (rhoV n) := by linarith
    have t5 : dot η r = dot (rhoV n) (rhoV n) := by linarith
    have hz : dot (η - r) (η - r) = 0 := by
      simp only [dL_sub, dR_sub]
      rw [d_comm r η]
      linarith
    have hηr : η = r := by
      funext a
      have h0 := (sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg ((η - r) a)).1 hz a (mem_univ a)
      have := mul_self_eq_zero.1 h0
      simpa [sub_eq_zero] using this
    have hs : StrictAnti fun a => 2 * (lam a : ℝ) + 2 * rhoV n a + rhoV n (π a) := by
      intro a b hab
      have := hst hab
      simp only [Pi.add_apply, hηr, hr, Function.comp] at this
      linarith
    have := harm_of_eq lam hlam π hs t4
    convert this using 1
    funext a
    simp only [Pi.add_apply, hηr, hr, Function.comp]
end GlobalTheory.CompanionTheory.SpinBound
