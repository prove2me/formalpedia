-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.DD_uEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:41:20.575479+00:00
-- url     : https://prove2.me/submissions/c4c9b3c8-dec8-49b6-8c5d-01d8c4368a1a

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_49.hex_e8.Thm_GlobalTheory_Amp_StabHaar_pw_e
import Theorems.hex_a6.hex_98.Thm_GlobalTheory_Amp_StabHaar_pw_w
import Theorems.hex_2d.hex_65.Thm_GlobalTheory_Amp_StabHaar_stabilizerDilationWeights_dualIsotropicVector
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_Amp_NfMid_esI_inj
import Theorems.hex_6b.hex_89.Thm_GlobalTheory_Amp_NfMid_wI_inj
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_Amp_Rad_eI_ne_esI
import Theorems.hex_81.hex_8f.Thm_GlobalTheory_Amp_Rad_eI_ne_wI
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_Amp_Rad_esI_inj
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_ce.hex_b8.Thm_GlobalTheory_Amp_Rad_esI_ne_wI
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_a2.hex_0c.Thm_GlobalTheory_Amp_Rad_wI_ne_esI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
import Theorems.hex_0f.hex_68.Thm_GlobalTheory_Amp_UEmb_eI_ne_esI
import Theorems.hex_31.hex_f5.Thm_GlobalTheory_Amp_UEmb_esI_inj
import Theorems.hex_80.hex_32.Thm_GlobalTheory_Amp_UEmb_esI_ne_eI
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Amp_UEmb_uEmb_inv
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_Amp_UEmb_u_ee
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_em
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_Amp_UEmb_u_es
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Amp_UEmb_u_me
import Theorems.hex_5f.hex_0c.Thm_GlobalTheory_Amp_UEmb_u_mm
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Amp_UEmb_u_ms
import Theorems.hex_09.hex_9e.Thm_GlobalTheory_Amp_UEmb_u_se
import Theorems.hex_d4.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_sm
import Theorems.hex_ea.hex_46.Thm_GlobalTheory_Amp_UEmb_u_ss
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


section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
private theorem UEmb_mI_eq_wI (m : Fin (k + 1)) : UEmb.mI k r m = wI k r m := Fin.ext rfl
private theorem uEmb_eI_wI_eq_zero (u : Matrix (Fin r) (Fin r) ℂ) (a : Fin r) (n : Fin (k + 1)) :
    uEmb k r u (eI k r a) (wI k r n) = 0 := by
  simp only [← UEmb_mI_eq_wI]; exact UEmb.u_em (u := u) (a := a) (n := n)
private theorem uEmb_wI_eI_eq_zero (u : Matrix (Fin r) (Fin r) ℂ) (a : Fin r) (m : Fin (k + 1)) :
    uEmb k r u (wI k r m) (eI k r a) = 0 := by
  simp only [← UEmb_mI_eq_wI]; exact UEmb.u_me (u := u) (b := a) (m := m)
private theorem uEmb_wI_wI_eq_ite (u : Matrix (Fin r) (Fin r) ℂ) (m n : Fin (k + 1)) :
    uEmb k r u (wI k r m) (wI k r n) = if m = n then 1 else 0 := by
  simp only [← UEmb_mI_eq_wI]; exact UEmb.u_mm (u := u) (m := m) (n := n)
private theorem uEmb_wI_esI_eq_zero (u : Matrix (Fin r) (Fin r) ℂ) (a : Fin r) (m : Fin (k + 1)) :
    uEmb k r u (wI k r m) (esI k r a) = 0 := by
  simp only [← UEmb_mI_eq_wI]; exact UEmb.u_ms (u := u) (b := a) (m := m)
private theorem uEmb_esI_wI_eq_zero (u : Matrix (Fin r) (Fin r) ℂ) (a : Fin r) (n : Fin (k + 1)) :
    uEmb k r u (esI k r a) (wI k r n) = 0 := by
  simp only [← UEmb_mI_eq_wI]; exact UEmb.u_sm (u := u) (a := a) (n := n)
private theorem star_ofReal_zpow (ε : ℝ) (n : ℤ) : star ((ε : ℂ) ^ n) = (ε : ℂ) ^ n := by
  rw [star_zpow₀, Complex.star_def, Complex.conj_ofReal]
private theorem DD_eq_uEmb_diagonal_zpow {ε : ℝ} (h : ε ≠ 0) :
    DD k r ε = uEmb k r (Matrix.diagonal fun a : Fin r => (ε : ℂ) ^ ((r : ℤ) - a.val)) := by
  have hc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  set d : Fin r → ℂ := fun a => (ε : ℂ) ^ ((r : ℤ) - a.val) with hd
  have hd0 : ∀ a, d a ≠ 0 := fun a => zpow_ne_zero _ hc
  have hD : Matrix.diagonal d * Matrix.diagonal (fun a => (d a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hd0 _)
  have hDi : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := Matrix.inv_eq_right_inv hD
  ext i j
  revert j
  refine Rad.cases3 (P := fun i => ∀ j, DD k r ε i j = uEmb k r (Matrix.diagonal d) i j) ?_ ?_ ?_ i
  · intro a j
    refine Rad.cases3 (P := fun j => DD k r ε (eI k r a) j = uEmb k r (Matrix.diagonal d) (eI k r a) j) ?_ ?_ ?_ j
    · intro b
      rw [UEmb.u_ee]
      simp only [DD, Matrix.diagonal_apply, Rad.eI_inj, pw_e, hd]
    · intro n
      rw [uEmb_eI_wI_eq_zero]
      simp only [DD, Matrix.diagonal_apply, Rad.eI_ne_wI, if_false]
    · intro b
      rw [UEmb.u_es]
      simp only [DD, Matrix.diagonal_apply, Rad.eI_ne_esI, if_false]
  · intro m j
    refine Rad.cases3 (P := fun j => DD k r ε (wI k r m) j = uEmb k r (Matrix.diagonal d) (wI k r m) j) ?_ ?_ ?_ j
    · intro b
      rw [uEmb_wI_eI_eq_zero]
      simp only [DD, Matrix.diagonal_apply, Rad.wI_ne_eI, if_false]
    · intro n
      rw [uEmb_wI_wI_eq_ite]
      simp only [DD, Matrix.diagonal_apply, Rad.wI_inj, pw_w, zpow_zero]
    · intro b
      rw [uEmb_wI_esI_eq_zero]
      simp only [DD, Matrix.diagonal_apply, Rad.wI_ne_esI, if_false]
  · intro a j
    refine Rad.cases3 (P := fun j => DD k r ε (esI k r a) j = uEmb k r (Matrix.diagonal d) (esI k r a) j) ?_ ?_ ?_ j
    · intro b
      rw [UEmb.u_se]
      simp only [DD, Matrix.diagonal_apply, Rad.esI_ne_eI, if_false]
    · intro n
      rw [uEmb_esI_wI_eq_zero]
      simp only [DD, Matrix.diagonal_apply, Rad.esI_ne_wI, if_false]
    · intro b
      rw [UEmb.u_ss, hDi]
      simp only [DD, Matrix.diagonal_apply, Rad.esI_inj, stabilizerDilationWeights_dualIsotropicVector]
      by_cases hab : a = b
      · subst hab
        simp only [if_true, hd, star_inv₀, star_ofReal_zpow, _root_.zpow_neg]
      · simp only [hab, Ne.symm hab, if_false, star_zero]
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {ε : ℝ} (h : ε ≠ 0) (β : Fin r → ℕ) (x : UTin β → ℂ) :
    ∃ x', DD k r ε * uEmb k r (upperIn β x) * (DD k r ε)⁻¹ = uEmb k r (upperIn β x') := by
  have hc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  rw [DD_eq_uEmb_diagonal_zpow h]
  set d : Fin r → ℂ := fun a => (ε : ℂ) ^ ((r : ℤ) - a.val) with hd
  have hd0 : ∀ a, d a ≠ 0 := fun a => zpow_ne_zero _ hc
  have hD : Matrix.diagonal d * Matrix.diagonal (fun a => (d a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hd0 _)
  have hDu : IsUnit (Matrix.diagonal d).det := Matrix.isUnit_det_of_right_inverse hD
  have hDi : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := Matrix.inv_eq_right_inv hD
  refine ⟨fun p => d p.1.1.1 * x p * (d p.1.1.2)⁻¹, ?_⟩
  rw [UEmb.uEmb_inv _ hDu, ← UEmb.uEmb_mul, ← UEmb.uEmb_mul, hDi]
  congr 1
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [upperIn, upper]
  by_cases hab : a < b
  · by_cases hβ : β a = β b
    · simp [hab, hβ]
    · simp [hab, hβ]
  · by_cases he : a = b
    · subst he
      simp [hd0]
    · simp [hab, he]
end GlobalTheory.Amp.StabHaar
