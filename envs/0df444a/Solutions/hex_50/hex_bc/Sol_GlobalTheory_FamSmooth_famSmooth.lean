-- Prove2me | solution 1 for GlobalTheory.FamSmooth.famSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:52:19.507485+00:00
-- url     : https://prove2.me/submissions/fc3f0195-737b-42ab-b03b-3488b0884434

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_FamSmooth_list_prod_mem
import Theorems.hex_1d.hex_3e.Thm_GlobalTheory_FamSmooth_contDiff_listProd
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_FamSmooth_contDiff_facs
import Theorems.hex_74.hex_a2.Thm_GlobalTheory_FamSmooth_contDiff_coef
import Theorems.hex_49.hex_a6.Thm_GlobalTheory_FamSmooth_contDiff_succ_of_partials
import Theorems.hex_c6.hex_47.Thm_GlobalTheory_FamSmooth_modRep_of_isURepOn
import Theorems.hex_d4.hex_27.Thm_GlobalTheory_FamSmooth_prod_update
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_51.hex_d0.Thm_GlobalTheory_TypeSum_SmoothFrechet_der_act
import Theorems.hex_d6.hex_55.Thm_GlobalTheory_TypeSum_SmoothFrechet_exists_frame
import Theorems.hex_41.hex_41.Thm_GlobalTheory_TypeSum_SmoothFrechet_hasDerivAt_act
import Theorems.hex_0b.hex_d8.Thm_GlobalTheory_TypeSum_SmoothFrechet_map_der_eq
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n k : ℕ}
namespace GlobalTheory.FamSmooth
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
    ∀ v ∈ GlobalTheory.TypeSum.Fam ε σ, Formalism.L2.Theta.SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ (v []) := by
  intro n ε H _ _ _ σ hσ v hv k Xs hX
  have h := modRep_of_isURepOn hσ
  obtain ⟨d, b, φ, hb⟩ := exists_frame ε
  have hmem : ∀ t, ∀ x ∈ (facs Xs).map (· t), x ∈ UJset ε := by
    intro t x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact exp_mem_UJ (hX i) (t i)
  have hmemD : ∀ (i : ℕ) t, ∀ x ∈ ((facs Xs).drop i).map (· t), x ∈ UJset ε := fun i t x hx =>
    hmem t x (by rw [List.map_drop] at hx; exact List.mem_of_mem_drop hx)
  have hmemT : ∀ (i : ℕ) t, ∀ x ∈ ((facs Xs).map (· t)).take i, x ∈ UJset ε := fun i t x hx =>
    hmem t x (List.mem_of_mem_take hx)
  let P : (Fin k → ℝ) → Mx n := fun t => ((facs Xs).map (· t)).prod
  have hPU : ∀ t, P t ∈ UJset ε := fun t => list_prod_mem _ (hmem t)
  have hPc : Continuous P := by
    letI := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
    letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℂ)
    exact (contDiff_listProd _ (contDiff_facs Xs)).continuous
  let B : Fin k → (Fin k → ℝ) → Mx n := fun i t => (((facs Xs).drop (i + 1)).map (· t)).prod
  have hBU : ∀ i t, B i t ∈ UJset ε := fun i t => list_prod_mem _ (hmemD _ t)
  let c : Fin k → Fin d → (Fin k → ℝ) → ℝ := fun i j t => φ j ((B i t)⁻¹ * Xs i * B i t)
  have hc : ∀ i j, ContDiff ℝ ∞ (c i j) := fun i j => contDiff_coef ε (φ j) (Xs i) (B i)
    (contDiff_listProd _ fun f hf => contDiff_facs Xs f (List.mem_of_mem_drop hf)) (hBU i)
  let F : Fam ε σ → (Fin k → ℝ) → H := fun u t => σ (P t) (u.1 [])
  have hd : ∀ (u : Fam ε σ) i t, HasDerivAt (fun s : ℝ => F u (Function.update t i s))
      (∑ j, c i j t • F (der σ (b j) u) t) (t i) := by
    intro u i t
    have hA : (((facs Xs).map (· t)).take i).prod ∈ UJset ε := list_prod_mem _ (hmemT _ t)
    have hB := hBU i t
    let Y : lie (Jm ε) := ⟨Xs i, hX i⟩
    have e1 : ∀ s, F u (Function.update t i s) =
        σ (((facs Xs).map (· t)).take i).prod ((act h (exp_mem_UJ (hX i) s) (act h hB u)).1 []) := by
      intro s
      show σ (((facs Xs).map (· (Function.update t i s))).prod) (u.1 []) = _
      rw [prod_update, sigma_mul hσ (mul_mem_UJ hA (exp_mem_UJ (hX i) s)) hB, sigma_mul hσ hA (exp_mem_UJ (hX i) s)]
      rfl
    have h1 := ((σ (((facs Xs).map (· t)).take i).prod).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (t i)
      (hasDerivAt_act h Y [] (act h hB u) (t i))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall e1)).congr_deriv ?_
    have eP : P t = (((facs Xs).map (· t)).take i).prod * NormedSpace.exp (t i • Xs i) * B i t := by
      have := prod_update Xs t i (t i)
      rwa [Function.update_eq_self] at this
    show σ _ ((act h _ (der σ Y (act h hB u))).1 []) = _
    rw [der_act]
    have e2 := map_der_eq hb 1 (adInv hB Y) u []
    simp only [ContinuousLinearMap.one_apply] at e2
    show σ _ (σ (NormedSpace.exp (t i • Xs i)) (σ (B i t) ((der σ (adInv hB Y) u).1 []))) = _
    rw [e2, ← sigma_mul hσ hA (exp_mem_UJ (hX i) (t i)),
      ← sigma_mul hσ (mul_mem_UJ hA (exp_mem_UJ (hX i) (t i))) hB, ← eP, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (σ (P t)).map_smul_of_tower _ _
  have key : ∀ m : ℕ, ∀ u : Fam ε σ, ContDiff ℝ m (F u) := by
    intro m
    induction m with
    | zero =>
      intro u
      rw [Nat.cast_zero, contDiff_zero]
      exact (hσ.2.2 (u.1 [])).comp_continuous hPc hPU
    | succ m ih =>
      intro u
      rw [Nat.cast_succ]
      exact contDiff_succ_of_partials m (F u) _ (hd u) fun i =>
        ContDiff.sum fun j _ => (contDiff_infty.1 (hc i j) m).smul (ih _)
  have eF : F ⟨v, hv⟩ = fun t => σ ((List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod) (v []) := by
    funext t
    simp [F, P, facs, List.map_ofFn, Function.comp_def]
  rw [← eF]
  exact contDiff_infty.2 fun m => key m ⟨v, hv⟩
end GlobalTheory.FamSmooth
