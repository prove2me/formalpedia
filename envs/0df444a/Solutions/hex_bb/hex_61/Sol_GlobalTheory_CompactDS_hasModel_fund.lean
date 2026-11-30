-- Prove2me | solution 1 for GlobalTheory.CompactDS.hasModel_fund
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:35.043879+00:00
-- url     : https://prove2.me/submissions/2a2249a5-0bde-483c-bb5b-09d446dfd89e

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_b8.hex_85.Thm_GlobalTheory_CompactDS_chr_sum
import Theorems.hex_fe.hex_e7.Thm_GlobalTheory_CompactDS_chr_single
import Theorems.hex_a3.hex_de.Thm_GlobalTheory_CompactDS_cdom_sum
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_CompactDS_cdom_single
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
namespace GlobalTheory.CompactDS
theorem _root_.solution {k : ℕ} (hk : k ≤ N) :
    HasModel (∑ t : Fin k, (Pi.single (Fin.castLE hk t) 1 : Fin N → ℝ)) := by
  classical
  have key : ∀ (g : Matrix (Fin N) (Fin N) ℂ) (i : Fin k → Fin N),
      ((Matrix.of fun i j : Fin k → Fin N => ∏ t, g (i t) (j t)) *ᵥ
        fun j => ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix j (Fin.castLE hk)).det) i =
        (g.submatrix i (Fin.castLE hk)).det := by
    intro g i
    have e : g.submatrix i (Fin.castLE hk) =
        fun t => ∑ j : Fin N, g (i t) j • fun s => (1 : Matrix (Fin N) (Fin N) ℂ) j (Fin.castLE hk s) := by
      funext t s
      simp [Finset.sum_apply, Matrix.one_apply]
    have e2 := (Matrix.detRowAlternating (n := Fin k) (R := ℂ)).toMultilinearMap.map_sum
      (fun t (j : Fin N) => g (i t) j • fun s => (1 : Matrix (Fin N) (Fin N) ℂ) j (Fin.castLE hk s))
    rw [e]
    refine Eq.trans ?_ e2.symm
    simp only [Matrix.mulVec, dotProduct, MultilinearMap.map_smul_univ, Matrix.of_apply, smul_eq_mul]
    rfl
  refine ⟨Fin k → Fin N, inferInstance, inferInstance, fun g => Matrix.of fun i j => ∏ t, g (i t) (j t),
    fun i => ∑ t, Pi.single (i t) 1,
    fun j => ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix j (Fin.castLE hk)).det,
    ?_, fun a b => ?_, fun g => ?_, fun i j => ?_, fun θ => ?_, ?_, fun θ => ?_, fun g i hi => ?_⟩
  · ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, funext_iff]
    simp
  · ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
      Finset.prod_mul_distrib]
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · have : Continuous fun g : Matrix (Fin N) (Fin N) ℂ => ∏ t, g (i t) (j t) :=
      continuous_finsetProd _ fun t _ => continuous_id.matrix_elem (i t) (j t)
    exact this.continuousOn
  · ext i j
    by_cases h : i = j
    · subst h
      simp [torus, chr_sum, chr_single]
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
      rw [Matrix.diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)
  · intro h
    have := congrFun h (Fin.castLE hk)
    rw [Matrix.submatrix_one _ (Fin.castLE_injective hk)] at this
    simp at this
  · funext i
    rw [key, Pi.smul_apply, smul_eq_mul, chr_sum, ← Matrix.det_mul_row]
    congr 1
    ext t s
    by_cases h : i t = Fin.castLE hk s <;> simp [torus, chr_single, h, Matrix.one_apply]
  · rw [key] at hi
    have hinj : Function.Injective i := by
      intro a b hab
      by_contra hne
      exact hi (Matrix.det_zero_of_row_eq hne (by funext s; simp [hab]))
    have hs : StrictMono (i ∘ Tuple.sort i) :=
      (Tuple.monotone_sort i).strictMono_of_injective (hinj.comp (Tuple.sort i).injective)
    have hle : ∀ (m : ℕ) (hm : m < k), m ≤ ((i ∘ Tuple.sort i) ⟨m, hm⟩ : ℕ) := by
      intro m
      induction m with
      | zero => exact fun _ => Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 : (i ∘ Tuple.sort i) ⟨m, by omega⟩ < (i ∘ Tuple.sort i) ⟨m + 1, hm⟩ :=
          hs (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
        rw [Fin.lt_def] at h2
        omega
    beta_reduce
    rw [← Equiv.sum_comp (Tuple.sort i)]
    exact cdom_sum _ fun t => cdom_single (hle t.1 t.2)
end GlobalTheory.CompactDS
