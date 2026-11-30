-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.prF_isPr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:55:37.486839+00:00
-- url     : https://prove2.me/submissions/8c0cc3d2-7f87-45b8-ab86-6c638c809b2d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_d7.hex_95.Thm_GlobalTheory_CompanionTheory_FlagHerm_Cm_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution {Q x : Mat n} {U : Set (Fin n → ℂ)} (h : IsPr Q U) (hx : x ∈ GLs n) : IsPr (prF Q x) (im x⁻¹ U) := by
  have hQ := h.herm
  have hQ2 := h.idem
  have hC : IsUnit (Cm Q x).det := isUnit_iff_ne_zero.2 (Cm_mem hQ hQ2 hx)
  have hCh : (Cm Q x)ᴴ = Cm Q x := by
    simp only [Cm, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  have hCD := Matrix.mul_nonsing_inv _ hC
  have hDC := Matrix.nonsing_inv_mul _ hC
  have hDh : ((Cm Q x)⁻¹)ᴴ = (Cm Q x)⁻¹ := by rw [conjTranspose_nonsing_inv, hCh]
  unfold prF
  have hCdef : Cm Q x = (x⁻¹ * Q)ᴴ * (x⁻¹ * Q) + (1 - Q) := rfl
  generalize (Cm Q x)⁻¹ = D at *
  generalize Cm Q x = C at *
  have hBQ : (x⁻¹ * Q) * Q = x⁻¹ * Q := by rw [Matrix.mul_assoc, hQ2]
  have hQB : Q * (x⁻¹ * Q)ᴴ = (x⁻¹ * Q)ᴴ := by
    rw [conjTranspose_mul, hQ, ← Matrix.mul_assoc, hQ2]
  generalize hB : x⁻¹ * Q = B at *
  have hR : (1 - Q) * Q = 0 := by rw [sub_mul, hQ2, Matrix.one_mul, sub_self]
  have hR' : Q * (1 - Q) = 0 := by rw [mul_sub, hQ2, Matrix.mul_one, sub_self]
  have hCQ : C * Q = Bᴴ * B := by
    rw [hCdef, add_mul, hR, add_zero, Matrix.mul_assoc, hBQ]
  have hQC : Q * C = Bᴴ * B := by
    rw [hCdef, mul_add, hR', add_zero, ← Matrix.mul_assoc, hQB]
  have hDB : D * (Bᴴ * B) = Q := by rw [← hCQ, ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  have hQD : Q * D = D * Q := by
    calc Q * D = D * (C * Q) * D := by rw [← Matrix.mul_assoc, hDC, Matrix.one_mul]
      _ = D * (Q * C) * D := by rw [hCQ, hQC]
      _ = D * Q * (C * D) := by simp only [Matrix.mul_assoc]
      _ = D * Q := by rw [hCD, Matrix.mul_one]
  have hPB : B * D * Bᴴ * B = B := by
    calc B * D * Bᴴ * B = B * (D * (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hDB, hBQ]
  refine ⟨by simp [conjTranspose_mul, hDh, Matrix.mul_assoc], ?_, fun v => ?_⟩
  · calc B * D * Bᴴ * (B * D * Bᴴ) = (B * D * Bᴴ * B) * D * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPB]
  · constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := (h.mem w).1 hw
      have : x⁻¹ *ᵥ w = B *ᵥ w := by rw [← hB, ← mulVec_mulVec, hw']
      simp only [this, mulVec_mulVec, hPB]
    · intro hv
      refine ⟨Q *ᵥ ((D * Bᴴ) *ᵥ v), (h.mem _).2 (by rw [mulVec_mulVec, hQ2]), ?_⟩
      show x⁻¹ *ᵥ (Q *ᵥ ((D * Bᴴ) *ᵥ v)) = v
      conv_rhs => rw [← hv]
      simp only [mulVec_mulVec, ← hB, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.FlagHerm
