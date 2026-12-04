-- Prove2me | solution 1 for GlobalTheory.TypeCharProduct.exists_enum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:24.087243+00:00
-- url     : https://prove2.me/submissions/9ce4c5ae-666c-44ca-a8c3-8e0b2e5b6c31

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_a5.Thm_GlobalTheory_GLm_HcAssoc_inPar_iff
import Theorems.hex_a3.hex_ff.Thm_GlobalTheory_GLm_ParBasic_br_apply
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_GLm_ParBasic_tl_apply
import Theorems.hex_b4.hex_d2.Thm_GlobalTheory_GLm_ParCoset_inPar_iff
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
attribute [local simp] Formalism.L2.Host.restr_apply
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



set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TypeCharProduct
theorem _root_.solution {ι κ : Type} [LinearOrder κ] (b : ι → κ) (d : κ → ℕ) (α : ∀ c, Gn p (d c) → ℂ)
    (j : ∀ c, Fin (d c) → ι) (hj : ∀ c, Function.Injective (j c)) (hb : ∀ c t, b (j c t) = c)
    (hs : ∀ i, ∃ t, j (b i) t = i) (l : List κ) (hl : l.Pairwise (· < ·)) :
    ∃ σ : Fin (degL (l.map fun c => (⟨d c, α c⟩ : Pc p))) → ι, Function.Injective σ ∧ (∀ t, b (σ t) ∈ l) ∧
      (∀ i, b i ∈ l → ∃ t, σ t = i) ∧ ∀ M : Matrix ι ι (ZMod p),
        (stdP (l.map fun c => (⟨d c, α c⟩ : Pc p)) _ (M.submatrix σ σ) ↔
          ∀ i k, b i ∈ l → b k ∈ l → b k < b i → M i k = 0) ∧
        stdF (l.map fun c => (⟨d c, α c⟩ : Pc p)) _ (M.submatrix σ σ) =
          (l.map fun c => α c (toG (M.submatrix (j c) (j c)))).prod := by
  induction l with
  | nil =>
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, by simp, fun M => ?_⟩
    simp [stdP, stdF]
  | cons c l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨σ, h1, h2, h3, h4⟩ := ih hl.2
    let τ : Fin (d c + degL (l.map fun c => (⟨d c, α c⟩ : Pc p))) → ι := Fin.append (j c) σ
    refine ⟨τ, ?_, ?_, ?_, fun M => ?_⟩
    · refine Fin.append_injective_iff.2 ⟨hj c, h1, fun s t h => ?_⟩
      have := hl.1 _ (h2 t)
      rw [← h, hb] at this
      exact lt_irrefl _ this
    · intro t
      refine Fin.addCases (motive := fun t => b (τ t) ∈ c :: l) (fun s => ?_) (fun s => ?_) t
      · simp [τ, hb]
      · simp [τ, h2]
    · intro i hi
      rcases List.mem_cons.1 hi with h | h
      · subst h
        obtain ⟨t, ht⟩ := hs i
        exact ⟨Fin.castAdd _ t, (Fin.append_left _ _ t).trans ht⟩
      · obtain ⟨t, ht⟩ := h3 i h
        exact ⟨Fin.natAdd _ t, (Fin.append_right _ _ t).trans ht⟩
    · have etl : tl (d c) (M.submatrix τ τ) = M.submatrix (j c) (j c) := by
        ext s t
        rw [GlobalTheory.GLm.ParBasic.tl_apply]
        simp [τ]
      have ebr : br (d c) _ (M.submatrix τ τ) = M.submatrix σ σ := by
        ext s t
        rw [GlobalTheory.GLm.ParBasic.br_apply]
        simp [τ]
      constructor
      · show InPar (d c) (M.submatrix τ τ) ∧ stdP _ _ (br (d c) _ (M.submatrix τ τ)) ↔ _
        rw [ebr, (h4 M).1, GlobalTheory.GLm.ParBasic.inPar_iff]
        simp only [τ, Matrix.submatrix_apply, Fin.append_left, Fin.append_right]
        constructor
        · rintro ⟨hA, hB⟩ i k hi hk hik
          rcases List.mem_cons.1 hi with hi' | hi'
          · rcases List.mem_cons.1 hk with hk' | hk'
            · rw [hi', hk'] at hik
              exact absurd hik (lt_irrefl _)
            · rw [hi'] at hik
              exact absurd hik (hl.1 _ hk').not_gt
          · rcases List.mem_cons.1 hk with hk' | hk'
            · subst hk'
              obtain ⟨s, rfl⟩ := h3 i hi'
              obtain ⟨t, ht⟩ := hs k
              rw [← ht]
              exact hA s t
            · exact hB i k hi' hk' hik
        · intro h
          refine ⟨fun s t => h _ _ (List.mem_cons_of_mem _ (h2 s)) (by simp [hb]) ?_, fun i k hi hk =>
            h i k (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hk)⟩
          rw [hb]
          exact hl.1 _ (h2 s)
      · show α c (toG (tl (d c) (M.submatrix τ τ))) * stdF _ _ (br (d c) _ (M.submatrix τ τ)) = _
        rw [etl, ebr, (h4 M).2, List.map_cons, List.prod_cons]
end GlobalTheory.TypeCharProduct
