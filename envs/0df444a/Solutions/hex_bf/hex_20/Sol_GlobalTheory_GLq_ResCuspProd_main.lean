-- Prove2me | solution 1 for GlobalTheory.GLq.ResCuspProd.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:21:55.841577+00:00
-- url     : https://prove2.me/submissions/d7abd9a1-3da1-461e-a130-eee382b08f34

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
import Theorems.hex_81.hex_78.Thm_GlobalTheory_GLq_ResCuspProd_isClass_of_isIrr
import Theorems.hex_04.hex_1e.Thm_GlobalTheory_GLq_ResCuspProd_isClass_hcL
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_GLq_ResCuspProd_res_left_zero
import Theorems.hex_f3.hex_a1.Thm_GlobalTheory_GLq_ResCuspProd_res_mul_const
import Theorems.hex_76.hex_9d.Thm_GlobalTheory_GLq_ResCuspProd_res_const_mul
import Theorems.hex_e0.hex_e5.Thm_GlobalTheory_GLq_ResCuspProd_sum_subsets_fin_succ
import Theorems.hex_fa.hex_40.Thm_GlobalTheory_GLq_ResCuspProd_degL_sort_map
import Theorems.hex_96.hex_49.Thm_GlobalTheory_GLq_ResCuspProd_degL_eq_sum
import Theorems.hex_42.hex_ca.Thm_GlobalTheory_GLq_ResCuspProd_sort_map_succ
import Theorems.hex_74.hex_d6.Thm_GlobalTheory_GLq_ResCuspProd_sort_insert_map_succ
import Theorems.hex_ce.hex_03.Thm_GlobalTheory_GLq_ResCuspProd_compl_map_succ
import Theorems.hex_d0.hex_1d.Thm_GlobalTheory_GLq_ResCuspProd_compl_insert_map_succ
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_GLq_ResCuspProd_collapse_mid
import Theorems.hex_e4.hex_ad.Thm_GlobalTheory_GLq_ResCuspProd_collapse_left
import Theorems.hex_fd.hex_b4.Thm_GlobalTheory_GLq_ResCuspProd_collapse_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_GLq_hcL_cons
import Theorems.hex_92.hex_97.Thm_GlobalTheory_GLq_hcL_nil
import Theorems.hex_38.hex_61.Thm_GlobalTheory_T_mackey_formula_harishChandra_restriction_induction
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
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.ResCuspProd
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : List (Pc g)) (a b : ℕ), degL L = a + b → (∀ p ∈ L, IsCusp p.2) →
    ∀ x y, res a b (hcL L (a + b)) x y =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin L.length))).filter (fun I => ∑ i ∈ I, (L.get i).1 = a),
        hcL ((I.sort (· ≤ ·)).map L.get) a x * hcL ((Iᶜ.sort (· ≤ ·)).map L.get) b y := by
  intro g _ L
  induction L with
  | nil =>
    intro a b hdeg _ x y
    have hab : a + b = 0 := by simpa [degL] using hdeg.symm
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [hcL_nil, res_left_zero 0 (0 + 0) rfl (fun _ => (1 : ℂ)) x y]
    have h0 : ∀ l : List (Fin 0), l.map ([] : List (Pc g)).get = [] := by
      intro l
      cases l with
      | nil => rfl
      | cons i _ => exact i.elim0
    simp [h0, hcL_nil]
  | cons p L ih =>
    intro a b hdeg hcusp x y
    obtain ⟨e, ρ⟩ := p
    have hdeg' : e + degL L = a + b := by simpa [degL] using hdeg
    have hρ : IsCusp ρ := hcusp ⟨e, ρ⟩ List.mem_cons_self
    have hL : ∀ p ∈ L, IsCusp p.2 := fun p hp => hcusp p (List.mem_cons_of_mem _ hp)
    have hρc : IsClass ρ := isClass_of_isIrr hρ.2.1
    have he0 : 0 < e := hρ.1
    rw [hcL_cons]
    unfold hc
    rw [GlobalTheory.T.mackey_formula_harishChandra_restriction_induction g e (degL L) a b (a + b) hdeg'.symm rfl (fun u v => ρ u * hcL L (degL L) v)
      (fun v u w => by simp only [hρc u w]) (fun u v w => by simp only [isClass_hcL L (degL L) v w]) x y]
    simp only [res_const_mul, res_mul_const]
    set S := (Finset.range (e + 1)).filter (fun i => i ≤ a ∧ a - i ≤ degL L) with hS
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i = 0),
      ← Finset.sum_filter_add_sum_filter_not (S.filter fun i => ¬ i = 0) (fun i => i = e)]
    rw [Finset.sum_eq_zero (s := (S.filter fun i => ¬ i = 0).filter fun i => ¬ i = e), add_zero]
    swap
    · intro i hi
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hi
      exact collapse_mid ρ hρ i (a - i) (degL L - (a - i)) (by omega) (by omega) _ x y
    rw [Finset.filter_eq', Finset.filter_eq']
    rw [Finset.sum_filter]
    erw [sum_subsets_fin_succ]
    rw [Finset.sum_add_distrib]
    have hget : ∀ j : Fin L.length, (⟨e, ρ⟩ :: L).get (Fin.succEmb L.length j) = L.get j := fun j => rfl
    have hsum : ∀ J : Finset (Fin L.length), ∑ j ∈ J, (L.get j).1 ≤ degL L := fun J => by
      rw [degL_eq_sum L]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
    have hcompl : ∀ J : Finset (Fin L.length), ∑ j ∈ Jᶜ, (L.get j).1 = degL L - ∑ j ∈ J, (L.get j).1 := fun J => by
      rw [degL_eq_sum L, ← Finset.sum_compl_add_sum J]
      omega
    congr 1
    · by_cases h0 : a ≤ degL L
      · rw [if_pos (by simp only [hS, Finset.mem_filter, Finset.mem_range]; omega), Finset.sum_singleton]
        have ih' := ih (a - 0) (degL L - (a - 0)) (by omega) hL
        rw [show a - 0 + (degL L - (a - 0)) = degL L by omega] at ih'
        simp only [ih']
        refine (collapse_left 0 (a - 0) (e - 0) (degL L - (a - 0)) rfl rfl rfl ρ
          (Finset.univ.filter fun I : Finset (Fin L.length) => ∑ i ∈ I, (L.get i).1 = a - 0)
          (fun (J : Finset (Fin L.length)) (n : ℕ) => hcL (List.map L.get (J.sort (· ≤ ·))) n)
          (fun (J : Finset (Fin L.length)) (n : ℕ) => hcL (List.map L.get (Jᶜ.sort (· ≤ ·))) n)
          (fun J n => isClass_hcL _ _) x y).trans ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [Finset.sum_map, hget]
        by_cases hJ : ∑ j ∈ J, (L.get j).1 = a
        · rw [if_pos (by omega), if_pos hJ]
          erw [sort_map_succ, compl_map_succ, sort_insert_map_succ]
          rw [hcL_cons, degL_sort_map, hcompl, hJ]
          rfl
        · rw [if_neg (by omega), if_neg hJ]
      · rw [if_neg (by simp only [hS, Finset.mem_filter, Finset.mem_range]; omega), Finset.sum_empty]
        refine (Finset.sum_eq_zero fun J _ => ?_).symm
        simp only [Finset.sum_map, hget]
        rw [if_neg]
        have := hsum J
        omega
    · by_cases he : e ≤ a
      · rw [if_pos (by simp only [hS, Finset.mem_filter, Finset.mem_range]; omega), Finset.sum_singleton]
        have ih' := ih (a - e) (degL L - (a - e)) (by omega) hL
        rw [show a - e + (degL L - (a - e)) = degL L by omega] at ih'
        simp only [ih']
        refine (collapse_right (a - e) (e - e) (degL L - (a - e)) (Nat.sub_self e) (by omega) ρ
          (Finset.univ.filter fun I : Finset (Fin L.length) => ∑ i ∈ I, (L.get i).1 = a - e)
          (fun (J : Finset (Fin L.length)) (n : ℕ) => hcL (List.map L.get (J.sort (· ≤ ·))) n)
          (fun (J : Finset (Fin L.length)) (n : ℕ) => hcL (List.map L.get (Jᶜ.sort (· ≤ ·))) n)
          (fun J n => isClass_hcL _ _) x y).trans ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_insert (by simp [Fin.succ_ne_zero])]
        simp only [Finset.sum_map, hget]
        by_cases hJ : ∑ j ∈ J, (L.get j).1 = a - e
        · rw [if_pos hJ, if_pos (by
            show e + ∑ j ∈ J, (L.get j).1 = a
            omega)]
          erw [sort_insert_map_succ, compl_insert_map_succ, sort_map_succ]
          rw [hcL_cons, degL_sort_map, hJ]
        · rw [if_neg hJ, if_neg (by
            show ¬ e + ∑ j ∈ J, (L.get j).1 = a
            omega)]
      · rw [if_neg (by simp only [hS, Finset.mem_filter, Finset.mem_range]; omega), Finset.sum_empty]
        refine (Finset.sum_eq_zero fun J _ => ?_).symm
        rw [Finset.sum_insert (by simp [Fin.succ_ne_zero])]
        rw [if_neg]
        show ¬ e + _ = a
        omega
end GlobalTheory.GLq.ResCuspProd
