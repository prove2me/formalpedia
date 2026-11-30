-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.mem_harmZ_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:37:10.001136+00:00
-- url     : https://prove2.me/submissions/26877fc1-d7ba-4f2e-b278-147257b3713d

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_step1
import Theorems.hex_6f.hex_9b.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_harm_of_perm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_eq_of_dom
import Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_mk
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_val
import Theorems.hex_4a.hex_d7.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_step1
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_range_of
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory.CompanionTheory.RealCount.LemmaH GlobalTheory.CompanionTheory.RealCountG.LemmaHG
namespace GlobalTheory.CompanionTheory.RealCountG
theorem _root_.solution {n : ℕ} (lam : Fin n → ℤ) (hl : Antitone lam) (ν : Fin n → ℤ)
    (hν : Antitone ν) (hD : DomLE (wtR ν) (m0 lam)) (w : Equiv.Perm (Fin n))
    (hw : Antitone (fun a => wtR ν (w a) - rhoV n (w a)))
    (hn : ∑ a, (m0 lam a) ^ 2 ≤ ∑ a, (wtR ν (w a) - rhoV n (w a) + rhoV n a) ^ 2) :
    ν ∈ harmZ lam := by
  rcases n with _ | N
  · exact harm_of_perm lam hl ν hν 1 (fun b => b.elim0)
  set y : Fin (N + 1) → ℝ := fun a => wtR ν (w a) - rhoV (N + 1) (w a) + rhoV (N + 1) a with hy
  have hfull : ∀ (f : Fin (N + 1) → ℝ), ∑ i ∈ Finset.range (N + 1), ex f i = ∑ a, f a := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => ex_val f a
  have hsq : ∀ (f : Fin (N + 1) → ℝ), ∑ i ∈ Finset.range (N + 1), (ex f i) ^ 2 = ∑ a, (f a) ^ 2 := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun i => (ex f i) ^ 2)]
    exact Finset.sum_congr rfl fun a _ => by rw [ex_val]
  have hmain := eq_of_dom N (ex (m0 lam)) (ex y)
    (by
      intro i hi
      have hi1 : i + 1 < N + 1 := by omega
      have hi0 : i < N + 1 := by omega
      rw [ex_mk _ hi0, ex_mk _ hi0, ex_mk _ hi1, ex_mk _ hi1]
      have hlt : (⟨i, hi0⟩ : Fin (N + 1)) < ⟨i + 1, hi1⟩ := Fin.mk_lt_mk.2 (by omega)
      have h1 : lam ⟨i + 1, hi1⟩ ≤ lam ⟨i, hi0⟩ := hl hlt.le
      have h2 : ((lam ⟨i + 1, hi1⟩ : ℤ) : ℝ) ≤ ((lam ⟨i, hi0⟩ : ℤ) : ℝ) := by exact_mod_cast h1
      have h3 := hw hlt.le
      simp only [hy, m0, rhoV] at h3 ⊢
      push_cast at h3 ⊢
      linarith)
    (by
      intro j hj
      rw [sum_range_of y _ hj (fun a => ex_val _ a), sum_range_of (m0 lam) _ hj (fun a => ex_val _ a)]
      have h := LemmaHG.step1 lam hl ν hν hD w hj
      have e1 : ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), y a =
          ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), (wtR ν (w a) - rhoV (N + 1) (w a)) +
            ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), rhoV (N + 1) a :=
        Finset.sum_add_distrib
      have e2 : ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), m0 lam a =
          ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), (m0 lam a - rhoV (N + 1) a) +
            ∑ a ∈ univ.filter (fun a : Fin (N + 1) => (a : ℕ) < j), rhoV (N + 1) a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1, e2]
      linarith)
    (by
      rw [hfull, hfull]
      have e1 : ∑ a, y a = ∑ a, wtR ν (w a) - ∑ a, rhoV (N + 1) (w a) + ∑ a, rhoV (N + 1) a := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [e1, Equiv.sum_comp w (wtR ν), Equiv.sum_comp w (rhoV (N + 1))]
      linarith [hD.2])
    (by
      rw [hsq, hsq]
      exact hn)
  refine harm_of_perm lam hl ν hν w.symm (fun b => ?_)
  have h1 := hmain (w.symm b) (w.symm b).2
  rw [ex_val, ex_val] at h1
  simp only [hy, Equiv.apply_symm_apply, wtR, rhoV, m0] at h1
  have h2 : ((ν b : ℤ) : ℝ) = ((2 * lam (w.symm b) + (((N + 1 : ℕ) : ℤ) - 1) - (((w.symm b : Fin (N + 1)) : ℕ) : ℤ) -
      ((b : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast h2
end GlobalTheory.CompanionTheory.RealCountG
