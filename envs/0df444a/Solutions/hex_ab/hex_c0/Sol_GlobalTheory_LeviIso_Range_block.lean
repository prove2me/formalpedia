-- Prove2me | solution 1 for GlobalTheory.LeviIso.Range.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:02.195136+00:00
-- url     : https://prove2.me/submissions/eef3c31d-0cb7-4e7f-b734-52d031b0b713

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIsotropicFlagSelfAdjointLeviIffBlock
import Theorems.hex_0c.hex_26.Thm_GlobalTheory_LeviIso_Range_left_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_3f.hex_68.Thm_GlobalTheory_LeviIso_IsFrame_lev_mul_B
import Theorems.hex_ba.hex_ab.Thm_GlobalTheory_LeviIso_IsFrame_lev_mul_JB
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_30.hex_55.Thm_P2M_GlobalTheory_LeviIso_IsFrame_J_B__0e637d8756e7
import Theorems.hex_18.hex_19.Thm_P2M_GlobalTheory_LeviIso_IsFrame_lev_mul_B__eaa7ed7141a1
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Range
variable {n n₀ a : ℕ} {j : Fin a → ℕ} {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool}
  {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ} {B₀ : Matrix (Fin n) (Fin n₀) ℂ}
  {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.LeviIso.Range
theorem _root_.solution (h : IsFrame ε ε₀ B B₀) {M : Matrix (Fin n) (Fin n) ℂ} (hU : Mᴴ * Jm ε * M = Jm ε)
    {x : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ} (h1 : ∀ i, M * B i = B i * x i)
    (h2 : ∀ i, Mᴴ * B i = B i * (x i)ᴴ) :
    (∀ i, (x i).det ≠ 0) ∧ inUJ ε₀ (B₀ᴴ * M * B₀) ∧ M = lev ε B B₀ x (B₀ᴴ * M * B₀) := by
  have hJJ : Jm ε * Jm ε = 1 := Jm_mul_self ε
  have hJH : (Jm ε)ᴴ = Jm ε := Jm_conjTranspose ε
  have hR : M * (Jm ε * Mᴴ * Jm ε) = 1 := mul_eq_one_comm.1 (left_inv hU)
  have hMJ : M * Jm ε * Mᴴ = Jm ε := by
    calc M * Jm ε * Mᴴ = M * (Jm ε * Mᴴ * Jm ε) * Jm ε := by
          simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
      _ = Jm ε := by rw [hR, Matrix.one_mul]
  have hy : ∀ i, ((B i)ᴴ * Jm ε * Mᴴ * Jm ε * B i) * x i = 1 := by
    intro i
    calc ((B i)ᴴ * Jm ε * Mᴴ * Jm ε * B i) * x i
        = (B i)ᴴ * Jm ε * (Mᴴ * Jm ε * (B i * x i)) := by simp only [Matrix.mul_assoc]
      _ = (B i)ᴴ * Jm ε * (Mᴴ * Jm ε * (M * B i)) := by rw [h1]
      _ = (B i)ᴴ * (Jm ε * Jm ε) * B i := by
          rw [← Matrix.mul_assoc (Mᴴ * Jm ε), hU]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJJ, Matrix.mul_one, h.1 i]
  have hdet : ∀ i, (x i).det ≠ 0 := fun i => Matrix.det_ne_zero_of_left_inverse (hy i)
  have hdetU : ∀ i, IsUnit (x i).det := fun i => isUnit_iff_ne_zero.2 (hdet i)
  have hA : ∀ i, Mᴴ * Jm ε * B i = Jm ε * B i * (x i)⁻¹ := by
    intro i
    have e : Mᴴ * Jm ε * B i * x i = Jm ε * B i := by
      rw [Matrix.mul_assoc (Mᴴ * Jm ε) (B i) (x i), ← h1 i, ← Matrix.mul_assoc (Mᴴ * Jm ε) M (B i), hU]
    calc Mᴴ * Jm ε * B i = Mᴴ * Jm ε * B i * x i * (x i)⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right (x i) _ (hdetU i)).symm
      _ = Jm ε * B i * (x i)⁻¹ := by rw [e]
  have hC : ∀ i, M * (Jm ε * B i) = Jm ε * B i * (x i)⁻¹ᴴ := by
    intro i
    have e : M * (Jm ε * B i) * (x i)ᴴ = Jm ε * B i := by
      calc M * (Jm ε * B i) * (x i)ᴴ = M * Jm ε * (B i * (x i)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = M * Jm ε * (Mᴴ * B i) := by rw [h2]
        _ = (M * Jm ε * Mᴴ) * B i := by simp only [Matrix.mul_assoc]
        _ = Jm ε * B i := by rw [hMJ]
    have hu : IsUnit ((x i)ᴴ).det := by
      rw [Matrix.det_conjTranspose]
      exact isUnit_iff_ne_zero.2 (star_ne_zero.2 (hdet i))
    calc M * (Jm ε * B i) = M * (Jm ε * B i) * (x i)ᴴ * ((x i)ᴴ)⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right ((x i)ᴴ) _ hu).symm
      _ = Jm ε * B i * (x i)⁻¹ᴴ := by rw [e, Matrix.conjTranspose_nonsing_inv]
  have e1 : ∀ i, (B i)ᴴ * (M * B₀) = 0 := by
    intro i
    have hBM : (B i)ᴴ * M = x i * (B i)ᴴ := by
      have := congrArg Matrix.conjTranspose (h2 i)
      simpa [Matrix.conjTranspose_mul] using this
    rw [← Matrix.mul_assoc, hBM, Matrix.mul_assoc, h.2.2.2.1 i, Matrix.mul_zero]
  have e2 : ∀ i, (B i)ᴴ * Jm ε * (M * B₀) = 0 := by
    intro i
    have hBJM : (B i)ᴴ * Jm ε * M = ((x i)⁻¹)ᴴ * ((B i)ᴴ * Jm ε) := by
      have := congrArg Matrix.conjTranspose (hA i)
      simpa [Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc] using this
    rw [← Matrix.mul_assoc, hBJM, Matrix.mul_assoc, h.J_B₀ i, Matrix.mul_zero]
  have hD : M * B₀ = B₀ * (B₀ᴴ * M * B₀) := by
    have s1 : ∀ i, B i * (B i)ᴴ * (M * B₀) = 0 := fun i => by
      rw [Matrix.mul_assoc, e1 i, Matrix.mul_zero]
    have s2 : ∀ i, Jm ε * B i * (B i)ᴴ * Jm ε * (M * B₀) = 0 := fun i => by
      rw [show Jm ε * B i * (B i)ᴴ * Jm ε * (M * B₀) = Jm ε * B i * ((B i)ᴴ * Jm ε * (M * B₀)) by
        simp only [Matrix.mul_assoc], e2 i, Matrix.mul_zero]
    calc M * B₀ = (∑ i, B i * (B i)ᴴ + ∑ i, Jm ε * B i * (B i)ᴴ * Jm ε + B₀ * B₀ᴴ) * (M * B₀) := by
          rw [h.2.2.2.2.2.2, Matrix.one_mul]
      _ = B₀ * (B₀ᴴ * M * B₀) := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul]
          simp only [s1, s2, Finset.sum_const_zero, zero_add]
          simp only [Matrix.mul_assoc]
  have hJB₀ : Jm ε * B₀ = B₀ * Jm ε₀ := h.2.2.2.2.2.1
  have hE : inUJ ε₀ (B₀ᴴ * M * B₀) := by
    show (B₀ᴴ * M * B₀)ᴴ * Jm ε₀ * (B₀ᴴ * M * B₀) = Jm ε₀
    calc (B₀ᴴ * M * B₀)ᴴ * Jm ε₀ * (B₀ᴴ * M * B₀)
        = B₀ᴴ * Mᴴ * (B₀ * Jm ε₀) * (B₀ᴴ * M * B₀) := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B₀ᴴ * Mᴴ * Jm ε * (B₀ * (B₀ᴴ * M * B₀)) := by
          rw [← hJB₀]
          simp only [Matrix.mul_assoc]
      _ = B₀ᴴ * (Mᴴ * Jm ε * M) * B₀ := by
          rw [← hD]
          simp only [Matrix.mul_assoc]
      _ = B₀ᴴ * B₀ * Jm ε₀ := by
          rw [hU, Matrix.mul_assoc, hJB₀, ← Matrix.mul_assoc]
      _ = Jm ε₀ := by rw [h.2.2.2.2.1, Matrix.one_mul]
  refine ⟨hdet, hE, ?_⟩
  apply h.ext
  · intro i
    rw [h1 i, h.lev_mul_B]
  · intro i
    rw [hC i, h.lev_mul_JB]
  · rw [hD, h.lev_mul_B₀]
end GlobalTheory.LeviIso.Range
