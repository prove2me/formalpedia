-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:16.238973+00:00
-- url     : https://prove2.me/submissions/8dabb631-69e6-4354-bbaf-127ce3c649eb

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_c3.hex_52.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_inG
import Theorems.hex_5e.hex_7e.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_lgen
import Theorems.hex_ae.hex_39.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_trace_re
import Theorems.hex_4d.hex_2e.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_umat_mul_inv
import Theorems.hex_57.hex_3f.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_conj_inG
import Theorems.hex_86.hex_8d.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_trace_swap
import Theorems.hex_83.hex_3b.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_am_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution {ε : Fin n → Bool} (g : UJ ε) (r : Fin n × Fin n) :
    ∑ q, ((∑ p, cf ε p * zc g p q * zc g p r : ℝ) : ℂ) • gen ε q = ((cf ε r : ℝ) : ℂ) • gen ε r := by
  have hre : ∀ p, ((trace (am g p * gen ε r)).re : ℂ) = trace (umat g⁻¹ * gen ε r * umat g * gen ε p) :=
    fun p => by
      show ((trace (umat g * gen ε p * umat g⁻¹ * gen ε r)).re : ℂ) = _
      rw [trace_re (conj_inG g (gen_inG ε p)) (gen_inG ε r)]
      exact trace_swap _ _ _ _
  calc ∑ q, ((∑ p, cf ε p * zc g p q * zc g p r : ℝ) : ℂ) • gen ε q
      = ∑ p, ((cf ε p * zc g p r : ℝ) : ℂ) • ∑ q, ((zc g p q : ℝ) : ℂ) • gen ε q := by
        simp only [Finset.smul_sum, smul_smul, Complex.ofReal_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        congr 1
        push_cast
        ring
    _ = ∑ p, ((cf ε p * zc g p r : ℝ) : ℂ) • am g p :=
        Finset.sum_congr rfl fun p _ => by rw [← am_eq]
    _ = ∑ p, (-((cf ε r : ℝ) : ℂ)) • (umat g * ((((cf ε p : ℝ) : ℂ) *
          trace (umat g⁻¹ * gen ε r * umat g * gen ε p)) • gen ε p) * umat g⁻¹) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        unfold am
        congr 1
        unfold zc
        push_cast
        rw [hre]
        ring
    _ = (-((cf ε r : ℝ) : ℂ)) • (umat g * (∑ p, (((cf ε p : ℝ) : ℂ) *
          trace (umat g⁻¹ * gen ε r * umat g * gen ε p)) • gen ε p) * umat g⁻¹) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    _ = ((cf ε r : ℝ) : ℂ) • gen ε r := by
        rw [lgen, Matrix.mul_neg, Matrix.neg_mul, neg_smul_neg]
        congr 1
        calc umat g * (umat g⁻¹ * gen ε r * umat g) * umat g⁻¹
            = (umat g * umat g⁻¹) * gen ε r * (umat g * umat g⁻¹) := by simp only [Matrix.mul_assoc]
          _ = gen ε r := by rw [umat_mul_inv, Matrix.one_mul, Matrix.mul_one]
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
