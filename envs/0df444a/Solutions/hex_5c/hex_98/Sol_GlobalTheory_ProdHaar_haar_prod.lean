-- Prove2me | solution 1 for GlobalTheory.ProdHaar.haar_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:15.912505+00:00
-- url     : https://prove2.me/submissions/f719d3e7-063c-475e-b5e5-9cac0e86897b

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_5f.hex_31.Thm_GlobalTheory_ProdHaar_sigmaFinite_map_of_injOn
import Theorems.hex_59.hex_53.Thm_GlobalTheory_ProdHaar_continuous_mulP
import Theorems.hex_36.hex_1b.Thm_GlobalTheory_ProdHaar_measurable_lmulQ
import Theorems.hex_9c.hex_ea.Thm_GlobalTheory_ProdHaar_measurable_rmulQ
import Theorems.hex_0d.hex_d4.Thm_GlobalTheory_ProdHaar_matrixPairProduct_map_left_invariant_first
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_ProdHaar_right_N
import Theorems.hex_0a.hex_96.Thm_GlobalTheory_ProdHaar_left_N
import Theorems.hex_8e.hex_67.Thm_GlobalTheory_ProdHaar_matrixPairProduct_map_right_invariant_first
import Theorems.hex_64.hex_96.Thm_GlobalTheory_ProdHaar_isClosed_Nset
import Theorems.hex_23.hex_30.Thm_GlobalTheory_ProdHaar_isClosed_Sset
import Theorems.hex_c2.hex_c8.Thm_GlobalTheory_ProdHaar_mul_injective
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_0a.hex_4e.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_inv_UH
import Theorems.hex_b0.hex_12.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_mem_UW
import Theorems.hex_64.hex_70.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_mul_inv_UH
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace GlobalTheory.ProdHaar
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (μ ν : Measure (MtM (2 * r + k + 1)))
    (hμ : IsHaarOnM (UWset k r z) μ) (hν : IsHaarOnM (Nset k r) ν)
    (hμr : IsRightInvM (UWset k r z) μ) (hνr : IsRightInvM (Nset k r) ν)
    (hnorm : ∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, h * n * h⁻¹ ∈ Nset k r)
    (hconj : ∀ h ∈ UWset k r z, ν.map (fun x : MtM (2 * r + k + 1) =>
      (fun i j => (h * Matrix.of x * h⁻¹) i j : MtM (2 * r + k + 1))) = ν) :
    IsHaarOnM (Sset k r z) ((μ.prod ν).map mulP) ∧ IsRightInvM (Sset k r z) ((μ.prod ν).map mulP) := by
  obtain ⟨hμs, hμ0, hμc, hμl⟩ := hμ
  obtain ⟨hνs, hν0, hνc, hνl⟩ := hν
  set T : Set (MtM (2 * r + k + 1) × MtM (2 * r + k + 1)) :=
    {x | Matrix.of x ∈ UWset k r z} ×ˢ {x | Matrix.of x ∈ Nset k r} with hTdef
  have hW : IsClosed {x : MtM (2 * r + k + 1) | Matrix.of x ∈ UWset k r z} :=
    (unitary_weyl_compact k r z hz hT).isClosed
  have hN : IsClosed {x : MtM (2 * r + k + 1) | Matrix.of x ∈ Nset k r} := isClosed_Nset
  have hS : IsClosed {x : MtM (2 * r + k + 1) | Matrix.of x ∈ Sset k r z} := isClosed_Sset hz hT
  have hTm : MeasurableSet T := hW.measurableSet.prod hN.measurableSet
  have hT0 : (μ.prod ν) Tᶜ = 0 := by
    rw [hTdef, Set.compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod]; exact mul_eq_zero_of_left hμc _
    · rw [Measure.prod_prod]; exact mul_eq_zero_of_right _ hνc
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · haveI : PolishSpace (MtM (2 * r + k + 1) × MtM (2 * r + k + 1)) :=
      { toSecondCountableTopology := inferInstance
        toIsCompletelyMetrizableSpace := MetricSpace.toIsCompletelyMetrizableSpace }
    refine sigmaFinite_map_of_injOn _ continuous_mulP hTm ?_ hT0
    intro p hp q hq e
    obtain ⟨e1, e2⟩ := mul_injective hp.1 hq.1 hp.2 hq.2 e
    exact Prod.ext e1 e2
  · intro h0
    rw [Measure.map_eq_zero_iff continuous_mulP.measurable.aemeasurable] at h0
    have hu := congrArg (fun ρ : Measure (MtM (2 * r + k + 1) × MtM (2 * r + k + 1)) => ρ Set.univ) h0
    simp only [Measure.coe_zero, Pi.zero_apply] at hu
    rw [← Set.univ_prod_univ, Measure.prod_prod] at hu
    rcases mul_eq_zero.mp hu with h | h
    · exact hμ0 (Measure.measure_univ_eq_zero.mp h)
    · exact hν0 (Measure.measure_univ_eq_zero.mp h)
  · have := Measure.map_apply (μ := μ.prod ν) continuous_mulP.measurable hS.measurableSet.compl
    refine this.trans (measure_mono_null ?_ hT0)
    intro p hp hpT
    exact hp ⟨_, hpT.1, _, hpT.2, rfl⟩
  · rintro _ ⟨h, hh, n, hn, rfl⟩
    have e : lmulQ (h * n) = lmulQ h ∘ lmulQ n := funext fun x => Matrix.mul_assoc h n (Matrix.of x)
    rw [e, ← Measure.map_map (measurable_lmulQ h) (measurable_lmulQ n), left_N, matrixPairProduct_map_left_invariant_first _ _ (hμl h hh)]
    have hae : ∀ᵐ x ∂μ, Matrix.of x ∈ UWset k r z := ae_iff.2 hμc
    filter_upwards [hae] with x hx
    refine ⟨_, ?_, hνl _ (hnorm _ (inv_mem_UW hx) _ hn)⟩
    rw [inv_inv_UH hx.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_UH hx.1, Matrix.one_mul]
  · rintro _ ⟨h, hh, n, hn, rfl⟩
    have e : rmulQ (h * n) = rmulQ n ∘ rmulQ h :=
      funext fun x => (Matrix.mul_assoc (Matrix.of x) h n).symm
    have hc := hconj _ (inv_mem_UW hh)
    rw [inv_inv_UH hh.1] at hc
    rw [e, ← Measure.map_map (measurable_rmulQ n) (measurable_rmulQ h),
      matrixPairProduct_map_right_invariant_first _ _ (mul_inv_UH hh.1) (hμr h hh) hc, right_N _ _ (hνr n hn)]
end GlobalTheory.ProdHaar
