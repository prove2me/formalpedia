-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:12:18.302134+00:00
-- url     : https://prove2.me/submissions/f2351bf9-7621-4584-9dc2-59f647e8e936

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_ad.hex_3f.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_core
import Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_mk
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_val
import Theorems.hex_6b.hex_94.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_card_filter_lt
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_range_of
import Theorems.hex_cc.hex_a6.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_lam_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (lam : Fin n → ℤ) (hl : StrictAnti lam) (ν : Fin n → ℤ) (hν : Antitone ν)
    (hD : DomLE (wtR ν) (m0 lam)) (w : Equiv.Perm (Fin n))
    (hw : Antitone (fun a => wtR ν (w a) - rhoV n (w a))) {k : ℕ} (hk : k ≤ n) :
    ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), (wtR ν (w a) - rhoV n (w a)) ≤
      ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), (m0 lam a - rhoV n a) := by
  classical
  set F := univ.filter (fun a : Fin n => (a : ℕ) < k) with hF
  set c : Fin n → ℝ := fun a => m0 lam a + 4 * ((a : ℕ) : ℝ) with hcdef
  set I : Finset ℕ := (F.map w.toEmbedding).map Fin.valEmbedding with hIdef
  have hmem : ∀ b : Fin n, (b : ℕ) ∈ I ↔ ((w.symm b : Fin n) : ℕ) < k := by
    intro b
    simp only [hIdef, hF, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, hx⟩
      have : w y = b := Fin.ext hx
      rw [← this]
      simpa using hy
    · intro h
      exact ⟨b, ⟨w.symm b, h, by simp⟩, rfl⟩
  have hcore := core n k (ex (wtR ν)) (ex c)
    (by
      intro i j hij hj
      rw [ex_mk _ hj, ex_mk _ (show i < n by omega)]
      have := hν (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.2 hij)
      simp only [wtR]
      exact_mod_cast this)
    (by
      intro i j hij hj
      rw [ex_mk _ hj, ex_mk _ (show i < n by omega)]
      have := lam_mono lam hl (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.2 hij)
      have h2 : ((lam ⟨j, hj⟩ : ℤ) : ℝ) + (j : ℝ) ≤ ((lam ⟨i, by omega⟩ : ℤ) : ℝ) + (i : ℝ) := by
        exact_mod_cast this
      simp only [hcdef, m0]
      linarith)
    (by
      intro j hj
      rw [sum_range_of (wtR ν) _ hj (fun a => ex_val _ a),
        sum_range_of (m0 lam) (fun i => ex c i - 4 * (i : ℝ)) hj
          (fun a => by simp only [ex_val, hcdef]; ring)]
      exact hD.1 j)
    I
    (by
      intro i hi
      simp only [hIdef, Finset.mem_map] at hi
      obtain ⟨x, _, rfl⟩ := hi
      exact x.2)
    (by simp [hIdef, hF, card_filter_lt hk])
    (by
      intro a ha b hb hbI
      have ha' : ∃ x : Fin n, (x : ℕ) = a := by
        simp only [hIdef, Finset.mem_map] at ha
        obtain ⟨x, _, hx⟩ := ha
        exact ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := ha'
      have hxk := (hmem x).1 ha
      have hbk : ¬ ((w.symm ⟨b, hb⟩ : Fin n) : ℕ) < k := fun h => hbI ((hmem ⟨b, hb⟩).2 h)
      have hle : w.symm x ≤ w.symm ⟨b, hb⟩ := Fin.le_def.2 (by omega)
      have := hw hle
      simp only [Equiv.apply_symm_apply, rhoV] at this
      rw [ex_val, ex_mk _ hb]
      linarith)
  have hL : ∑ i ∈ I, (ex (wtR ν) i + (i : ℝ)) = ∑ a ∈ F, (wtR ν (w a) + ((w a : ℕ) : ℝ)) := by
    simp only [hIdef, Finset.sum_map, Equiv.coe_toEmbedding, Fin.valEmbedding_apply, ex_val]
  have hR : ∑ i ∈ Finset.range k, (ex c i - 4 * (i : ℝ) + (i : ℝ)) =
      ∑ a ∈ F, (m0 lam a + ((a : ℕ) : ℝ)) :=
    sum_range_of (fun a => m0 lam a + ((a : ℕ) : ℝ)) _ hk
      (fun a => by simp only [ex_val, hcdef]; ring)
  rw [hL, hR] at hcore
  have e1 : ∑ a ∈ F, (wtR ν (w a) - rhoV n (w a)) =
      ∑ a ∈ F, (wtR ν (w a) + ((w a : ℕ) : ℝ)) - ∑ a ∈ F, (((n : ℝ) - 1) / 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [rhoV]; ring
  have e2 : ∑ a ∈ F, (m0 lam a - rhoV n a) =
      ∑ a ∈ F, (m0 lam a + ((a : ℕ) : ℝ)) - ∑ a ∈ F, (((n : ℝ) - 1) / 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [rhoV]; ring
  rw [e1, e2]
  linarith
end GlobalTheory.CompanionTheory.RealCount.LemmaH
