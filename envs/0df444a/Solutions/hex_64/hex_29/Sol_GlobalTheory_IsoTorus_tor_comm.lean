-- Prove2me | solution 1 for GlobalTheory.IsoTorus.tor_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:12.369798+00:00
-- url     : https://prove2.me/submissions/7a6ca758-10c9-4d94-abf9-e04275758af1

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_88.hex_10.Thm_GlobalTheory_IsoTorus_tor_P
import Theorems.hex_03.hex_5d.Thm_GlobalTheory_IsoTorus_Q_tor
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
theorem _root_.solution {P Q p q : Matrix (Fin n) (Fin n) ℂ} (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0)
    (hQP : Q * P = 0) (hpq : p * q = 1) (h1 : P * (p * P) = p * P) (h2 : P * (q * P) = q * P)
    (h3 : Q * p * Q = Q * p) (h4 : Q * q * Q = Q * q) {c d : ℂ} (hcd : c * d = 1) :
    (tor P Q c d * p * tor P Q d c * q - 1) * P = 0 ∧ Q * (tor P Q c d * p * tor P Q d c * q - 1) = 0 ∧
      (1 - P) * (tor P Q c d * p * tor P Q d c * q - 1) * (1 - Q) = 0 := by
  have e1 : tor P Q d c * (q * P) = d • (q * P) := by
    calc tor P Q d c * (q * P) = tor P Q d c * P * (q * P) := by rw [mul_assoc, h2]
      _ = d • (q * P) := by rw [tor_P hP hQP, smul_mul_assoc, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul, one_mul]
    simp only [mul_assoc]
    rw [e1, mul_smul_comm, mul_smul_comm, ← mul_assoc p q P, hpq, one_mul, tor_P hP hQP, smul_smul,
      mul_comm d c, hcd, one_smul, sub_self]
  · calc Q * (tor P Q c d * p * tor P Q d c * q - 1)
        = Q * tor P Q c d * p * tor P Q d c * q - Q := by simp only [mul_sub, mul_one, mul_assoc]
      _ = (d • Q) * p * tor P Q d c * q - Q := by rw [Q_tor hQ hQP]
      _ = d • (Q * p * Q * tor P Q d c * q) - Q := by rw [h3]; simp only [smul_mul_assoc]
      _ = d • (Q * p * (Q * tor P Q d c) * q) - Q := by simp only [mul_assoc]
      _ = d • (Q * p * (c • Q) * q) - Q := by rw [Q_tor hQ hQP]
      _ = (d * c) • (Q * p * Q * q) - Q := by rw [mul_smul_comm, smul_mul_assoc, smul_smul]
      _ = 0 := by rw [mul_comm d c, hcd, one_smul, h3, mul_assoc, hpq, mul_one, sub_self]
  · have f1 : (1 - P) * tor P Q c d = 1 - P + (d - 1) • Q := by
      simp only [tor, mul_add, sub_mul, one_mul, mul_one, mul_smul_comm, hP, hPQ, sub_self, smul_zero,
        add_zero, sub_zero] <;> module
    have f2 : tor P Q d c * (1 - Q) = 1 - Q + (d - 1) • P := by
      simp only [tor, mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, hPQ, hQ, smul_zero, add_zero] <;>
        module
    have f3 : q * (1 - Q) = (1 - Q) * (q * (1 - Q)) := by
      have : Q * (q * (1 - Q)) = 0 := by simp only [mul_sub, mul_one, ← mul_assoc, h4, sub_self]
      rw [sub_mul, one_mul, this, sub_zero]
    have f4 : p * (1 - Q) = (1 - Q) * (p * (1 - Q)) := by
      have : Q * (p * (1 - Q)) = 0 := by simp only [mul_sub, mul_one, ← mul_assoc, h3, sub_self]
      rw [sub_mul, one_mul, this, sub_zero]
    have g1 : (1 - P + (d - 1) • Q) * (1 - Q) = (1 - P) * (1 - Q) := by
      rw [add_mul, smul_mul_assoc, mul_sub Q, mul_one, hQ, sub_self, smul_zero, add_zero]
    have g2 : (1 - P + (d - 1) • Q) * P = 0 := by
      rw [add_mul, smul_mul_assoc, hQP, smul_zero, add_zero, sub_mul, one_mul, hP, sub_self]
    have g3 : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hQ, sub_self, sub_zero]
    have main : (1 - P) * (tor P Q c d * p * tor P Q d c * q) * (1 - Q) = (1 - P) * (1 - Q) := by
      calc (1 - P) * (tor P Q c d * p * tor P Q d c * q) * (1 - Q)
          = (1 - P) * tor P Q c d * p * tor P Q d c * ((1 - Q) * (q * (1 - Q))) := by
            rw [← f3]; simp only [mul_assoc]
        _ = (1 - P) * tor P Q c d * p * (tor P Q d c * (1 - Q)) * (q * (1 - Q)) := by
            simp only [mul_assoc]
        _ = (1 - P) * tor P Q c d * p * (1 - Q + (d - 1) • P) * (q * (1 - Q)) := by rw [f2]
        _ = (1 - P) * tor P Q c d * (p * (1 - Q) + (d - 1) • (p * P)) * (q * (1 - Q)) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (1 - P) * tor P Q c d * ((1 - Q) * (p * (1 - Q)) + (d - 1) • (P * (p * P))) * (q * (1 - Q)) := by
            rw [← f4, h1]
        _ = (1 - P + (d - 1) • Q) * ((1 - Q) * (p * (1 - Q)) + (d - 1) • (P * (p * P))) * (q * (1 - Q)) := by
            rw [f1]
        _ = (1 - P) * (1 - Q) * (p * (1 - Q)) * (q * (1 - Q)) := by
            rw [mul_add, ← mul_assoc (1 - P + (d - 1) • Q) (1 - Q), g1, mul_smul_comm,
              ← mul_assoc (1 - P + (d - 1) • Q) P, g2, zero_mul, smul_zero, add_zero]
        _ = (1 - P) * (1 - Q) * (p * ((1 - Q) * (q * (1 - Q)))) := by simp only [mul_assoc]
        _ = (1 - P) * (1 - Q) * (p * (q * (1 - Q))) := by rw [← f3]
        _ = (1 - P) * (1 - Q) * (1 - Q) := by rw [← mul_assoc p q, hpq, one_mul]
        _ = (1 - P) * (1 - Q) := by rw [mul_assoc, g3]
    rw [mul_sub (1 - P), mul_one, sub_mul, main, sub_self]
end GlobalTheory.IsoTorus
