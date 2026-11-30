-- Prove2me | solution 1 for GlobalTheory.FrameStep.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:41.914961+00:00
-- url     : https://prove2.me/submissions/a51b74e9-c888-412e-83e3-b23da58c1dde

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.FrameStep
theorem _root_.solution (hσ : ∀ y, σ (σ y) = y) {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
    {x : Fin 1 → Fin (M + 1) → E} {a : F} {B : Matrix (Fin (M + 1)) (Fin M) E}
    {J' : Matrix (Fin M) (Fin M) E} (h : StepData σ J x a B J') :
    (consCol x B).det ≠ 0 ∧ ∃ (L₁ : Matrix (Fin 1) (Fin (M + 1)) E) (L : Matrix (Fin M) (Fin (M + 1)) E)
      (c : Matrix (Fin 1) (Fin 1) E),
      L₁ = c * (cT (σ : E →+* E) (Matrix.of x).transpose * J) ∧ L₁ * (Matrix.of x).transpose = 1 ∧
      L * (Matrix.of x).transpose = 0 ∧ L * B = 1 ∧ (Matrix.of x).transpose * L₁ + B * L = 1 ∧
      cT (σ : E →+* E) (Matrix.of x).transpose * J * B = 0 ∧
      cT (σ : E →+* E) B * J * (Matrix.of x).transpose = 0 := by
  obtain ⟨⟨hJ, -⟩, ha, hxx, hxB, hJ', -, hdet⟩ := h
  set X : Matrix (Fin (M + 1)) (Fin 1) E := (Matrix.of x).transpose with hXdef
  have ha' : algebraMap F E a ≠ 0 := by simpa using ha
  have hXB : cT (σ : E →+* E) X * J * B = 0 := by
    ext i j
    have := hxB j
    rw [Subsingleton.elim i 0]
    simp only [hE, Formalism.UG.hform] at this
    simp only [Matrix.mul_apply, cT, Finset.sum_mul, Matrix.zero_apply]
    rw [Finset.sum_comm, ← this]
    rfl
  have hXX : cT (σ : E →+* E) X * J * X = Matrix.of fun _ _ => algebraMap F E a := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [hE, Formalism.UG.hform] at hxx
    simp only [Matrix.mul_apply, cT, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm, ← hxx]
    rfl
  have hcJ : cT (σ : E →+* E) J = J := by
    ext i j; exact hJ i j
  have hcc : cT (σ : E →+* E) (cT (σ : E →+* E) X) = X := by
    ext i j; exact hσ _
  have hBX : cT (σ : E →+* E) B * J * X = 0 := by
    have := congrArg (cT (σ : E →+* E)) hXB
    rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hcc, hcJ, ← Matrix.mul_assoc] at this
    rw [this]
    ext i j; simp [cT]
  let c : Matrix (Fin 1) (Fin 1) E := Matrix.of fun _ _ => (algebraMap F E a)⁻¹
  set L₁ := c * (cT (σ : E →+* E) X * J) with hL₁
  set L := J'⁻¹ * (cT (σ : E →+* E) B * J) with hL
  have h11 : L₁ * X = 1 := by
    rw [hL₁, Matrix.mul_assoc, hXX]
    ext i j
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply, c, ha']
  have h12 : L₁ * B = 0 := by rw [hL₁, Matrix.mul_assoc, hXB, Matrix.mul_zero]
  have h21 : L * X = 0 := by rw [hL, Matrix.mul_assoc, hBX, Matrix.mul_zero]
  have h22 : L * B = 1 := by
    rw [hL, Matrix.mul_assoc, ← hJ']
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) E :=
    Matrix.of (Fin.cons (α := fun _ => Fin (M + 1) → E) (L₁ 0) L)
  have hQP : Q * consCol x B = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact (congrFun (congrFun h11 0) 0).trans (by simp)
    · exact (congrFun (congrFun h12 0) j).trans (by simp [Matrix.one_apply, (Fin.succ_ne_zero j).symm])
    · exact (congrFun (congrFun h21 i) 0).trans (by simp [Matrix.one_apply])
    · exact (congrFun (congrFun h22 i) j).trans (by simp [Matrix.one_apply])
  have hPQ : consCol x B * Q = 1 := mul_eq_one_comm.1 hQP
  refine ⟨?_, L₁, L, c, rfl, h11, h21, h22, ?_, hXB, hBX⟩
  · intro h0
    have := congrArg Matrix.det hQP
    rw [Matrix.det_mul, h0] at this
    simp at this
  · rw [← hPQ]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    rfl
end GlobalTheory.FrameStep
