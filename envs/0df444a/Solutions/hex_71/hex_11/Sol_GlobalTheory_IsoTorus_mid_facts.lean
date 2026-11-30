-- Prove2me | solution 1 for GlobalTheory.IsoTorus.mid_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:02.359557+00:00
-- url     : https://prove2.me/submissions/44d8e895-3c4c-43e3-a812-8a15bd74c299

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution {J P : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J = 1) (hJ' : Jᴴ = J)
    (h : Pᴴ = P) (h' : P * P = P) (hi : P * J * P = 0) :
    (mid J P)ᴴ = mid J P ∧ mid J P * mid J P = mid J P ∧ J * mid J P = mid J P ∧ mid J P * J = mid J P ∧
      P * mid J P = 0 ∧ mid J P * P = 0 ∧
      (mid J P).trace = (1 / 2 : ℂ) * (1 + J).trace - P.trace := by
  have hJJ : ∀ x : Matrix (Fin n) (Fin n) ℂ, J * (J * x) = x := fun x => by rw [← mul_assoc, hJ, one_mul]
  have hPP : ∀ x : Matrix (Fin n) (Fin n) ℂ, P * (P * x) = P * x := fun x => by rw [← mul_assoc, h']
  have hi' : P * (J * P) = 0 := by rw [← mul_assoc, hi]
  have hi'' : ∀ x : Matrix (Fin n) (Fin n) ℂ, P * (J * (P * x)) = 0 := fun x => by
    rw [← mul_assoc, ← mul_assoc, hi, zero_mul]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have htr1 : (J * (P * J)).trace = P.trace := by rw [Matrix.trace_mul_comm, mul_assoc, hJ, mul_one]
  have htr2 : (J * P).trace = 0 := by
    calc (J * P).trace = (J * P * P).trace := by rw [mul_assoc, h']
      _ = (P * (J * P)).trace := Matrix.trace_mul_comm (J * P) P
      _ = 0 := by rw [hi', Matrix.trace_zero]
  have htr3 : (P * J).trace = 0 := by rw [Matrix.trace_mul_comm]; exact htr2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mid, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hJ', h, hs]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ]
    module
  · simp only [mid, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ, hPP, h', hi', hi'',
      mul_zero, sub_zero, add_zero]
    module
  · simp only [mid, mul_smul_comm]
    simp only [mul_sub, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ]
    module
  · simp only [mid, smul_mul_assoc]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ]
    module
  · simp only [mid, mul_smul_comm]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ, hPP, h', hi', hi'',
      mul_zero, zero_mul, sub_zero, add_zero]
    module
  · simp only [mid, smul_mul_assoc]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ, hJ, hPP, h', hi', hi'',
      mul_zero, zero_mul, sub_zero, add_zero]
    module
  · simp only [mid, Matrix.trace_smul, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hJJ,
      hPP, hi', hi'', Matrix.trace_sub, Matrix.trace_add, htr1, htr2, htr3, smul_eq_mul]
    ring
end GlobalTheory.IsoTorus
