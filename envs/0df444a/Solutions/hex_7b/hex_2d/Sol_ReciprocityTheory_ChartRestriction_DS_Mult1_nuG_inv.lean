-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.nuG_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:57.76679+00:00
-- url     : https://prove2.me/submissions/b79be321-d242-4148-89de-bc2f1cd29530

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_22.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_of_psiG
import Theorems.hex_00.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_mem
import Theorems.hex_49.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_mul
import Theorems.hex_f9.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_measurableEmbedding_psiG
import Theorems.hex_91.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_map_nuG
import Theorems.hex_ef.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_left
import Theorems.hex_95.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_finite
import Theorems.hex_fd.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_nuG_eq_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
section
end
section
variable {k r : ℕ}
end
section
variable {k r : ℕ}
private theorem nuG_map_eq_of_psiG_comm {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ)
    (f : Formalism.REAL.UJ (epsG k r) → Formalism.REAL.UJ (epsG k r)) (hf : Measurable f)
    (F : Mt k r → Mt k r) (hF : Measurable F) (hcomm : ∀ x, psiG k r (f x) = F (psiG k r x))
    (hFμ : μ.map F = μ) : (nuG μ).map f = nuG μ := by
  have he := measurableEmbedding_psiG k r
  have key : ((nuG μ).map f).map (psiG k r) = μ := by
    rw [Measure.map_map he.measurable hf]
    have hc : psiG k r ∘ f = F ∘ psiG k r := funext hcomm
    rw [hc, ← Measure.map_map hF he.measurable, map_nuG hμ, hFμ]
  calc (nuG μ).map f = (((nuG μ).map f).map (psiG k r)).comap (psiG k r) := (he.comap_map _).symm
    _ = nuG μ := by
      rw [key]
      try rfl
private theorem nuG_isOpenPosMeasure {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) :
    (nuG μ).IsOpenPosMeasure := by
  obtain ⟨c, hc, he⟩ := nuG_eq_smul hμ
  haveI hHaar : (Formalism.REAL.muG (epsG k r)).IsHaarMeasure := by
    first
      | infer_instance
      | (unfold Formalism.REAL.muG; infer_instance)
  constructor
  intro U hU hne
  rw [he, Measure.smul_apply]
  have h0 := hU.measure_ne_zero (Formalism.REAL.muG (epsG k r)) hne
  first
    | exact smul_ne_zero hc h0
    | exact mul_ne_zero (ENNReal.coe_ne_zero.2 hc) h0
end
section
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end
end ReciprocityTheory.ChartRestriction.DS.Mult1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) : (nuG μ).IsInvInvariant := by
  haveI := nuG_left hμ
  haveI := nuG_finite hμ
  haveI := nuG_isOpenPosMeasure hμ
  haveI hH : (nuG μ).IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance, toIsMulLeftInvariant := inferInstance,
      toIsOpenPosMeasure := inferInstance }
  haveI hR : (nuG μ).IsMulRightInvariant := by
    constructor
    intro u
    refine nuG_map_eq_of_psiG_comm hμ _ (continuous_mul_right u).measurable (Formalism.FourierDecayAlt.B.rmulF (psiM k r u)) ?_
      (fun x => ?_) (hμ.right _ (psiM_mem u))
    · apply Continuous.measurable
      unfold Formalism.FourierDecayAlt.B.rmulF
      exact continuous_id.matrix_mul continuous_const
    · rw [Formalism.FourierDecayAlt.B.rmulF, of_psiG, psiG, psiM_mul]
      try rfl
  haveI hFi : IsFiniteMeasureOnCompacts (nuG μ).inv := by
    first
      | infer_instance
      | exact ⟨fun K hK => by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  haveI hLi : (nuG μ).inv.IsMulLeftInvariant := by infer_instance
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (nuG μ).inv = c • nuG μ :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : Formalism.REAL.UJ (epsG k r))
  have hSc : IsCompact (K ∪ K⁻¹) := hK.union hK.inv
  have hpos : 0 < nuG μ (K ∪ K⁻¹) := by
    obtain ⟨t, htK, hto, h1t⟩ := mem_nhds_iff.1 hK1
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hto.measure_ne_zero (nuG μ) ⟨_, h1t⟩))
      (measure_mono (htK.trans Set.subset_union_left))
  have hfin : nuG μ (K ∪ K⁻¹) ≠ ∞ := hSc.measure_lt_top.ne
  have hSinv : (K ∪ K⁻¹)⁻¹ = K ∪ K⁻¹ := by
    rw [Set.union_inv, inv_inv, Set.union_comm]
  have h2 : nuG μ (K ∪ K⁻¹) = (c : ℝ≥0∞) * nuG μ (K ∪ K⁻¹) := by
    have h1 : (nuG μ).inv (K ∪ K⁻¹) = nuG μ (K ∪ K⁻¹) := by rw [Measure.inv_apply, hSinv]
    rw [hc, Measure.smul_apply] at h1
    first
      | exact h1.symm
      | (rw [ENNReal.smul_def] at h1; exact h1.symm)
      | (simp only [ENNReal.smul_def, smul_eq_mul] at h1; exact h1.symm)
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have h3 : (c : ℝ≥0∞) * nuG μ (K ∪ K⁻¹) = 1 * nuG μ (K ∪ K⁻¹) := by
      rw [one_mul]
      exact h2.symm
    first
      | exact (ENNReal.mul_left_inj hpos.ne' hfin).1 h3
      | exact (ENNReal.mul_right_inj hpos.ne' hfin).1 h3
      | exact ENNReal.mul_right_cancel hpos.ne' hfin h3
      | exact (ENNReal.mul_eq_mul_left hpos.ne' hfin).1 (by rw [mul_comm, h3, mul_comm])
      | exact (ENNReal.mul_left_inj hpos.ne' hfin).1 (by rw [mul_comm, h3, mul_comm])
      | exact (ENNReal.mul_right_inj hpos.ne' hfin).1 (by rw [mul_comm, h3, mul_comm])
  constructor
  rw [hc, ENNReal.coe_eq_one.1 hc1, one_smul]
end ReciprocityTheory.ChartRestriction.DS.Mult1
