-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.norm_inner_fF_le_half_sq_add_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:07.547624+00:00
-- url     : https://prove2.me/submissions/fb692f82-98d7-46c0-a919-b8b8e4d6ae91

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Theorems.hex_61.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_exp_neg_potential_conj
import Theorems.hex_ec.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_KType_continuous_op
import Theorems.hex_98.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_integrable_dk_of_continuous
import Theorems.hex_b9.hex_60.Thm_ReciprocityTheory_ChartRestriction_DS_inner_fF_eq_integral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_dk_props
import Theorems.hex_e2.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_kschur_coef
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
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (lam : Fin n → ℝ) {Λ : Fin n → ℝ} (T : KType ε Λ) (z : PCoord ε → ℂ)
    (u v : T.V) :
    ‖⟪u, fF ε lam T (pmat z) v⟫_ℂ‖ ≤ (‖u‖ ^ 2 + (Module.finrank ℂ T.V : ℝ) *
      ∫ k, Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) ^ 2 * ‖⟪v, T.op k T.w⟫_ℂ‖ ^ 2 ∂(dk ε)) / 2 := by
  have := (dk_props ε).1
  have hD : (0:ℝ) ≤ Module.finrank ℂ T.V := Nat.cast_nonneg _
  have hfc := continuous_exp_neg_potential_conj lam z
  have hop := KType_continuous_op T
  have hcu : Continuous (fun k : KG ε => ‖⟪u, T.op k T.w⟫_ℂ‖ ^ 2) :=
    (continuous_const.inner (hop.clm_apply continuous_const)).norm.pow 2
  have hcv : Continuous (fun k : KG ε => ‖⟪v, T.op k T.w⟫_ℂ‖ ^ 2) :=
    (continuous_const.inner (hop.clm_apply continuous_const)).norm.pow 2
  have hGc : Continuous (fun k : KG ε => ((Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) : ℝ) : ℂ) *
      (⟪T.op k T.w, v⟫_ℂ * ⟪u, T.op k T.w⟫_ℂ)) :=
    (Complex.continuous_ofReal.comp hfc).mul (((hop.clm_apply continuous_const).inner continuous_const).mul
      (continuous_const.inner (hop.clm_apply continuous_const)))
  have hks := kschur_coef T u T.w
  rw [T.w_norm] at hks
  have hi1 : Integrable (fun k : KG ε => ‖⟪u, T.op k T.w⟫_ℂ‖ ^ 2 / 2) (dk ε) := integrable_dk_of_continuous (hcu.div_const 2)
  have hi2 : Integrable (fun k : KG ε => Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) ^ 2 *
      ‖⟪v, T.op k T.w⟫_ℂ‖ ^ 2 / 2) (dk ε) := integrable_dk_of_continuous (((hfc.pow 2).mul hcv).div_const 2)
  calc ‖⟪u, fF ε lam T (pmat z) v⟫_ℂ‖
      = (Module.finrank ℂ T.V : ℝ) * ‖∫ k, ((Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) : ℝ) : ℂ) *
        (⟪T.op k T.w, v⟫_ℂ * ⟪u, T.op k T.w⟫_ℂ) ∂(dk ε)‖ := by
        rw [inner_fF_eq_integral, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD]
    _ ≤ (Module.finrank ℂ T.V : ℝ) * ∫ k, ‖((Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) : ℝ) : ℂ) *
        (⟪T.op k T.w, v⟫_ℂ * ⟪u, T.op k T.w⟫_ℂ)‖ ∂(dk ε) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hD
    _ ≤ (Module.finrank ℂ T.V : ℝ) * ∫ k, (‖⟪u, T.op k T.w⟫_ℂ‖ ^ 2 / 2 +
        Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) ^ 2 * ‖⟪v, T.op k T.w⟫_ℂ‖ ^ 2 / 2) ∂(dk ε) := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_dk_of_continuous (continuous_norm.comp hGc)) (hi1.add hi2)
          (fun k => ?_)) hD
        have he := (Real.exp_pos (-Ph lam (toMK k⁻¹ * pmat z * toMK k))).le
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg he]
        rw [norm_inner_symm (T.op k T.w) v]
        nlinarith [sq_nonneg (‖⟪u, T.op k T.w⟫_ℂ‖ - Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k)) *
          ‖⟪v, T.op k T.w⟫_ℂ‖)]
    _ = _ := by
        rw [integral_add hi1 hi2, integral_div, integral_div]
        linear_combination hks / 2
end ReciprocityTheory.ChartRestriction.DS
