-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.exists_real_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:21:16.963624+00:00
-- url     : https://prove2.me/submissions/41a5e44e-85de-416f-b80f-0edb7babde80

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_22.hex_2a.Thm_GlobalTheory_GaugeTransport_exists_unitary_equiv
import Theorems.hex_f4.hex_2c.Thm_GlobalTheory_GaugeTransport_realUJ_eq
import Theorems.hex_ea.hex_03.Thm_GlobalTheory_GaugeTransport_exists_perm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_93.hex_53.Thm_Formalism_UG_P_cT_conj_eq
import Theorems.hex_c3.hex_c0.Thm_GlobalTheory_FlagMeas_gauge_map_of_iso
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
namespace GlobalTheory.GaugeTransport
theorem _root_.solution {n m : ℕ} (hn : m = n) (ε : Fin n → Bool) (ε' : Fin m → Bool) (κ : ℂ ≃+* ℂ)
    (hκ : (∀ z, κ z = z) ∨ ∀ z, κ z = starRingEnd ℂ z)
    (B : Matrix (Fin n) (Fin m) ℂ) (B' : Matrix (Fin m) (Fin n) ℂ) (h1 : B * B' = 1) (h2 : B' * B = 1)
    (hB : Bᴴ * Formalism.REAL.Jm ε * B = Formalism.REAL.Jm ε') :
    ∃ T : Formalism.REAL.UJ ε' ≃ₜ* Formalism.REAL.UJ ε, (∀ g, uMat (T g) = B * (uMat g).map κ * B') ∧
      ∀ c c' : ℝ, IsGauge ε c → IsGauge ε' c' →
        (ENNReal.ofReal c' • Formalism.REAL.muG ε').map T = ENNReal.ofReal c • Formalism.REAL.muG ε := by
  subst hn
  have k1 : ∀ z, κ (starRingEnd ℂ z) = starRingEnd ℂ (κ z) := by
    rcases hκ with h | h <;> simp [h]
  have k2 : ∀ z, κ (κ z) = z := by
    rcases hκ with h | h <;> simp [h]
  have k3 : ∀ z, ‖κ z‖ = ‖z‖ := by
    rcases hκ with h | h <;> simp [h]
  have k4 : Continuous κ := by
    rcases hκ with h | h
    · exact (funext h : (κ : ℂ → ℂ) = id) ▸ continuous_id
    · exact (funext h : (κ : ℂ → ℂ) = starRingEnd ℂ) ▸ Complex.continuous_conj
  have k5 : (Formalism.REAL.Jm ε').map κ = Formalism.REAL.Jm ε' := by
    ext i j
    simp only [Formalism.REAL.Jm, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  obtain ⟨T₀, hT₀⟩ := exists_unitary_equiv κ (starRingEnd ℂ) (starRingEnd ℂ) k1 (Formalism.REAL.Jm ε')
    (Formalism.REAL.Jm ε) B B' h1 h2 (by rw [Formalism.UG.P.cT_conj_eq, hB, k5])
  let T₁ : Formalism.REAL.UJ ε' ≃* Formalism.REAL.UJ ε :=
    ((MulEquiv.subgroupCongr (realUJ_eq ε').symm).trans T₀).trans (MulEquiv.subgroupCongr (realUJ_eq ε))
  have hT₁ : ∀ g, uMat (T₁ g) = B * (uMat g).map κ * B' := fun g =>
    hT₀ (MulEquiv.subgroupCongr (realUJ_eq ε').symm g)
  have hT₂ : ∀ g, uMat (T₁.symm g) = (B' * uMat g * B).map κ := by
    intro g
    have := hT₁ (T₁.symm g)
    rw [T₁.apply_symm_apply] at this
    have e : B' * uMat g * B = (uMat (T₁.symm g)).map κ := by
      rw [this]
      calc _ = (B' * B) * (uMat (T₁.symm g)).map κ * (B' * B) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
    rw [e]
    ext i j
    exact (k2 _).symm
  have hE := (Formalism.REAL.isClosedEmbeddingMatrix m ε).1
  have hE' := (Formalism.REAL.isClosedEmbeddingMatrix m ε').1
  have c1 : Continuous T₁ := by
    refine hE.isInducing.continuous_iff.2 ?_
    have : (fun g : Formalism.REAL.UJ ε => uMat g) ∘ T₁ = fun g => B * (uMat g).map κ * B' := funext hT₁
    rw [this]
    exact (continuous_const.matrix_mul (hE'.continuous.matrix_map k4)).matrix_mul continuous_const
  have c2 : Continuous T₁.symm := by
    refine hE'.isInducing.continuous_iff.2 ?_
    have : (fun g : Formalism.REAL.UJ ε' => uMat g) ∘ T₁.symm = fun g => (B' * uMat g * B).map κ := funext hT₂
    rw [this]
    exact ((continuous_const.matrix_mul hE.continuous).matrix_mul continuous_const).matrix_map k4
  let T : Formalism.REAL.UJ ε' ≃ₜ* Formalism.REAL.UJ ε := { T₁ with continuous_toFun := c1, continuous_invFun := c2 }
  have hT : ∀ g, uMat (T g) = B * (uMat g).map κ * B' := hT₁
  refine ⟨T, hT, fun c c' hc hc' => ?_⟩
  obtain ⟨π, hπ⟩ := exists_perm (IsUnit.of_mul_eq_one B' h1) hB
  let S : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).submatrix (Equiv.refl _) π
  have hS1 : ∀ M : Matrix (Fin m) (Fin m) ℂ, M * S = M.submatrix id π := fun M =>
    Matrix.mul_submatrix_one _ _ M
  have hS2 : ∀ M : Matrix (Fin m) (Fin m) ℂ, S * M = M.submatrix π.symm id := fun M =>
    Matrix.one_submatrix_mul _ _ M
  have hS3 : ∀ M : Matrix (Fin m) (Fin m) ℂ, Sᴴ * M = M.submatrix π id := by
    intro M
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    exact Matrix.one_submatrix_mul _ _ M
  have hSJ : Sᴴ * Formalism.REAL.Jm ε * S = Formalism.REAL.Jm ε' := by
    rw [hS3, hS1]
    ext i j
    simp [Formalism.REAL.Jm, Matrix.diagonal_apply, hπ]
  have hSS : Sᴴ * S = 1 := by
    rw [hS1, Matrix.conjTranspose_submatrix]
    ext i j
    simp [Matrix.one_apply]
  have hSB : (S * B') * (B * Sᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B', h2, Matrix.one_mul, mul_eq_one_comm, hSS]
  have hJ' : B'ᴴ * Formalism.REAL.Jm ε' * B' = Formalism.REAL.Jm ε := by
    rw [← hB]
    calc _ = (B * B')ᴴ * Formalism.REAL.Jm ε * (B * B') := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp
  let w : Formalism.REAL.UJ ε := ⟨⟨S * B', B * Sᴴ, hSB, mul_eq_one_comm.1 hSB⟩, by
    change (S * B')ᴴ * Formalism.REAL.Jm ε * (S * B') = Formalism.REAL.Jm ε
    calc _ = B'ᴴ * (Sᴴ * Formalism.REAL.Jm ε * S) * B' := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hSJ, hJ']⟩
  refine GlobalTheory.FlagMeas.gauge_map_of_iso m m ε' ε rfl T (T.symm w) (fun g => ?_) c' c hc' hc
  have e : uMat (T (T.symm w * g * (T.symm w)⁻¹)) = ((uMat g).map κ).submatrix π.symm π.symm := by
    rw [map_mul, map_mul, map_inv, T.apply_symm_apply]
    change S * B' * uMat (T g) * (B * Sᴴ) = _
    rw [hT]
    calc _ = S * (B' * B) * (uMat g).map κ * (B' * B) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = S * (uMat g).map κ * Sᴴ := by rw [h2, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by
        rw [hS2, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.mul_submatrix_one]
        rfl
  rw [e]
  unfold Formalism.REAL.hs
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← k3 ((uMat g - 1) i j)]
  simp [Matrix.one_apply, apply_ite κ]
end GlobalTheory.GaugeTransport
