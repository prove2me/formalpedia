-- Prove2me | solution 1 for GlobalTheory.JointHarm.MinorBottom.eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:31.531565+00:00
-- url     : https://prove2.me/submissions/85bc9add-aaa9-4c08-aede-59f9f5301fdc

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMinorProductTranslateJointLowestWeight
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_JointHarm_MinorBottom_revTail_val
import Theorems.hex_aa.hex_34.Thm_GlobalTheory_JointHarm_MinorBottom_revTail_mul_self
import Theorems.hex_77.hex_a2.Thm_GlobalTheory_JointHarm_MinorBottom_revTail_symm
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_JointHarm_MinorBottom_comm_Jm_iff
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_JointHarm_MinorBottom_perm_conj
import Theorems.hex_3b.hex_97.Thm_GlobalTheory_JointHarm_MinorBottom_perm_mem_Kset
import Theorems.hex_11.hex_f5.Thm_GlobalTheory_JointHarm_MinorBottom_Kset_KC
import Theorems.hex_7f.hex_56.Thm_GlobalTheory_JointHarm_MinorBottom_KC_mul
import Theorems.hex_e6.hex_fb.Thm_GlobalTheory_JointHarm_MinorBottom_detP_submatrix
import Theorems.hex_2b.hex_ad.Thm_GlobalTheory_JointHarm_MinorBottom_detM_submatrix
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_JointHarm_MinorBottom_det_lo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e5.hex_46.Thm_GlobalTheory_JointHarm_DeltaEig_fsub_delta
import Theorems.hex_10.hex_19.Thm_GlobalTheory_JointHarm_fact_one_mul_adj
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MinorBottom
namespace GlobalTheory.JointHarm.MinorBottom
theorem _root_.solution (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (p q : D.what₂.Tau → ℕ)
    (ap am : D.what₂.Tau → ℕ → ℕ) (x₁ x₂ x₃ : D.what₂.Tau → ℤ) (hmn : m ≤ n) (hpq : ∀ τ, p τ + q τ = m)
    (hε : ∀ τ a, ε τ a = decide ((a : ℕ) < p τ)) (hap : ∀ τ a b, a ≤ b → b < p τ → ap τ b ≤ ap τ a)
    (ham : ∀ τ a b, a ≤ b → b < q τ → am τ b ≤ am τ a)
    (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ)
    (hk : ∀ τ, k τ ∈ GlobalTheory.Dec.KC (ε τ)) (hup : ∀ τ a b, k τ a b ≠ 0 → a ≤ b) (hk0 : ∀ τ a, k τ a a ≠ 0)
    (hu : ∀ τ, IsUnit (u τ) ∧ GlobalTheory.Dec.IsLo (u τ)) :
    fact ε x₁ x₂ x₃ k u
        (fact ε x₁ x₂ x₃ (fun τ => (revTail m (p τ)).permMatrix ℂ) 1 (delta p q ap am : PolF D m n)) =
      (∏ τ, (∏ a, k τ a a ^ wtK (p τ) (ap τ) (am τ) (x₁ τ) (x₂ τ) a) *
          ∏ j, u τ j j ^ wtU (p τ) (q τ) (ap τ) (am τ) (x₃ τ) j) •
        fact ε x₁ x₂ x₃ (fun τ => (revTail m (p τ)).permMatrix ℂ) 1 (delta p q ap am : PolF D m n) := by
  obtain ⟨-, hmul, -⟩ := GlobalTheory.JointHarm.fact_one_mul_adj D m n ε x₁ x₂ x₃
  have hσ : ∀ τ a, ε τ (revTail m (p τ) a) = ε τ a := by
    intro τ a
    rw [hε, hε, revTail_val]
    split_ifs with h <;> simp [h]
  set κ : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ := fun τ => (revTail m (p τ)).permMatrix ℂ with hκ
  have hκK : ∀ τ, κ τ ∈ GlobalTheory.Dec.KC (ε τ) := fun τ => Kset_KC (perm_mem_Kset _ _ (hσ τ))
  have hκ2 : κ * κ = 1 := by
    funext τ
    simp [hκ, ← Matrix.permMatrix_mul, revTail_mul_self]
  have hk' : ∀ τ, (κ * k * κ) τ ∈ GlobalTheory.Dec.KC (ε τ) := fun τ => KC_mul (KC_mul (hκK τ) (hk τ)) (hκK τ)
  have hsub : ∀ τ, (κ * k * κ) τ = (k τ).submatrix (revTail m (p τ)) (revTail m (p τ)) :=
    fun τ => perm_conj _ (revTail_symm _) _
  have h1 : ∀ τ, IsUnit ((1 : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) τ) := fun _ => isUnit_one
  have e1 : fact ε x₁ x₂ x₃ k u * fact ε x₁ x₂ x₃ κ 1 =
      fact ε x₁ x₂ x₃ κ 1 * fact ε x₁ x₂ x₃ (κ * k * κ) u := by
    rw [← hmul _ _ _ _ hk hκK (fun τ => (hu τ).1) h1, ← hmul _ _ _ _ hκK hk' h1 (fun τ => (hu τ).1),
      ← mul_assoc, ← mul_assoc, hκ2, one_mul, one_mul, mul_one]
  have hd := GlobalTheory.JointHarm.DeltaEig.fsub_delta D m n ε p q ap am hmn hpq hε hap ham (κ * k * κ) u hk' (by
    intro τ a b hab
    rw [hsub, Matrix.submatrix_apply] at hab
    have h2 : (revTail m (p τ) a : ℕ) ≤ revTail m (p τ) b := hup τ _ _ hab
    have h3 := (comm_Jm_iff _ _).1 (hk τ).2 _ _ hab
    rw [hσ, hσ, hε, hε, decide_eq_decide] at h3
    rw [revTail_val, revTail_val] at h2
    have := a.isLt
    have := b.isLt
    simp only [Fin.le_def]
    split_ifs at h2 <;> omega) hu
  rw [← Module.End.mul_apply, e1, Module.End.mul_apply, ← map_smul]
  congr 1
  rw [fact, LinearMap.smul_apply, AlgHom.toLinearMap_apply, hd, smul_smul, fchar, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hu0 : ∀ j, u τ j j ≠ 0 := by
    have := ((Matrix.isUnit_iff_isUnit_det _).1 (hu τ).1).ne_zero
    rw [det_lo (hu τ).2, Finset.prod_ne_zero_iff] at this
    exact fun j => this j (Finset.mem_univ _)
  rw [hsub, detP_submatrix _ _ (hσ τ) _ (hup τ), detM_submatrix _ _ (hσ τ) _ (hup τ), det_lo (hu τ).2,
    mul_mul_mul_comm, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow,
    ← Finset.prod_mul_distrib]
  congr 1
  · rw [← Equiv.prod_comp (revTail m (p τ)) (fun a => (if ε τ a then k τ a a else 1) ^ x₁ τ *
        (if ε τ a then 1 else k τ a a) ^ x₂ τ),
      ← Equiv.prod_comp (revTail m (p τ)) (fun a => k τ a a ^ wtK (p τ) (ap τ) (am τ) (x₁ τ) (x₂ τ) a),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := a.isLt
    have hp := hpq τ
    rw [hσ, hε, Matrix.submatrix_apply, wtK, revTail_val]
    by_cases h : (a : ℕ) < p τ
    · simp [h, zpow_add₀ (hk0 τ _), mul_comm]
    · have h4 : m - 1 - (p τ + (m - 1 - a)) = a - p τ := by omega
      simp only [h, if_false, decide_false, Bool.false_eq_true, _root_.one_zpow, one_mul, h4]
      rw [if_neg (by omega), zpow_add₀ (hk0 τ _), mul_comm]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add₀ (hu0 j)]
    congr 1
    simp only [wtU]
    ring
end GlobalTheory.JointHarm.MinorBottom
