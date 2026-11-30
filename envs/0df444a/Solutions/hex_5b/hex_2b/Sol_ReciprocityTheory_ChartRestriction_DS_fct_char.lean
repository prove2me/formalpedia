-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:29.528465+00:00
-- url     : https://prove2.me/submissions/9636f7d4-e170-4b8e-90e6-a73e303a4127

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_70.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_fct_op_inner
import Theorems.hex_26.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_fct_trace_star
import Theorems.hex_31.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_fct_schur_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_conj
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
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (T : S7.KType ε Λ) (b c : T.V) :
    ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) *
        ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪b, T.op k c⟫_ℂ ∂(S7.muK ε) =
      ⟪b, c⟫_ℂ := by
  set e := stdOrthonormalBasis ℂ T.V
  let P : Fin (Module.finrank ℂ T.V) → T.V →L[ℂ] T.V := fun a => (innerSL ℂ (e a)).smulRight c
  let Lf : Fin (Module.finrank ℂ T.V) → (T.V →L[ℂ] T.V) →L[ℂ] ℂ :=
    fun a => (innerSL ℂ b).comp (ContinuousLinearMap.apply ℂ T.V (e a))
  have hLf : ∀ a (B : T.V →L[ℂ] T.V), Lf a B = ⟪b, B (e a)⟫_ℂ := fun a B => rfl
  have hpt : ∀ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪b, T.op k c⟫_ℂ =
      ∑ a, Lf a (T.op k * P a * T.op k⁻¹) := by
    intro k
    rw [fct_trace_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hLf]
    simp only [ContinuousLinearMap.mul_apply, P, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul, inner_smul_right]
    congr 1
    rw [← fct_op_inner T k (e a) (T.op k⁻¹ (e a)), ← ContinuousLinearMap.mul_apply, op_mul_inv,
      ContinuousLinearMap.one_apply]
  have hint : ∀ a, Integrable (fun k => T.op k * P a * T.op k⁻¹) (S7.muK ε) :=
    fun a => fct_integrable (cont_conj T _)
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun a _ => (fct_integrable ((Lf a).continuous.comp (cont_conj T (P a))) :
    Integrable (fun k => Lf a (T.op k * P a * T.op k⁻¹)) (S7.muK ε))), Finset.mul_sum]
  have h1 : ∀ a, ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) *
      ∫ k, Lf a (T.op k * P a * T.op k⁻¹) ∂(S7.muK ε) = ⟪e a, c⟫_ℂ * ⟪b, e a⟫_ℂ := by
    intro a
    rw [ContinuousLinearMap.integral_comp_comm _ (hint a), ← smul_eq_mul, ← map_smul, fct_schur_gen, map_smul, hLf,
      ContinuousLinearMap.one_apply, smul_eq_mul]
    congr 1
    simp [P, LinearMap.trace_smulRight]
  simp_rw [h1]
  rw [← e.sum_inner_mul_inner b c]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
end ReciprocityTheory.ChartRestriction.DS
