-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.pd_ZZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:56.779116+00:00
-- url     : https://prove2.me/submissions/bf3b142b-dfed-469f-81ee-5830b01ee5d9

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
import Theorems.hex_5c.hex_1a.Thm_Formalism_MainNotions_flipOneThree_Pf_pdZ_eq
import Theorems.hex_28.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_pdW_transpose
import Theorems.hex_6e.hex_ee.Thm_Formalism_MainNotions_flipOneThree_Pf_pdW_sq
import Theorems.hex_e1.hex_74.Thm_Formalism_MainNotions_flipOneThree_Pf_cofY_mapMatrix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : (genY A r).det • (cofY A r).mapMatrix (pdZ A r) =
    ((pdW A r).det * (genY A r).det ^ (r - 1)) • genY A r := by
  have hWW := pdW_sq A r
  have hWT := pdW_transpose A r
  have hadjW : (pdW A r).adjugate = (pdW A r).det • pdW A r := by
    calc (pdW A r).adjugate = (pdW A r).adjugate * (pdW A r * pdW A r) := by
          rw [hWW, Matrix.mul_one]
      _ = ((pdW A r).adjugate * pdW A r) * pdW A r := by rw [Matrix.mul_assoc]
      _ = (pdW A r).det • pdW A r := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hmapW : (pdW A r).map (cofY A r) = pdW A r := by
    ext i j
    simp only [Matrix.map_apply, pdW]
    split_ifs <;> simp
  have hmap : (cofY A r).mapMatrix (pdZ A r) = (pdZ A r).adjugate.transpose * pdW A r := by
    conv_lhs => rw [pdZ_eq]
    rw [AlgHom.mapMatrix_apply, Matrix.map_mul, hmapW, Matrix.transpose_map]
    have h1 : (genY A r).adjugate.map (cofY A r) = ((genY A r).map (cofY A r)).adjugate :=
      RingHom.map_adjugate (cofY A r).toRingHom (genY A r)
    rw [h1, ← AlgHom.mapMatrix_apply, cofY_mapMatrix]
  rw [hmap]
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r
    · ext i
      exact Fin.elim0 i
    · ext i j
      fin_cases i
      fin_cases j
      simp [pdZ, pdW, genY, Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.mul_apply]
  · have hadjadj : (genY A r).adjugate.adjugate = (genY A r).det ^ (r - 2) • genY A r := by
      rw [Matrix.adjugate_adjugate _ (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
    have hZ : (pdZ A r).adjugate =
        ((pdW A r).det * (genY A r).det ^ (r - 2)) • (pdW A r * (genY A r).transpose) := by
      rw [pdZ_eq, Matrix.adjugate_mul_distrib, hadjW, ← Matrix.adjugate_transpose, hadjadj,
        Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hZ, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hWT,
      Matrix.smul_mul, Matrix.mul_assoc, hWW, Matrix.mul_one, smul_smul]
    congr 1
    rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    ring
end Formalism.MainNotions.flipOneThree.Pf
