-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.haarMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:07:45.535134+00:00
-- url     : https://prove2.me/submissions/c9fae06c-98ac-4f79-a3ac-82eb2db33054

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
import Theorems.hex_e5.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugationHaarMap_phi_closedEmb
import Theorems.hex_f8.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugationHaarMap_phi_mem
import Theorems.hex_a1.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugationHaarMap_conj_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open scoped InnerProductSpace ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
namespace ConjugationHaarMap
variable {k r : ℕ}
private theorem det_unit_of_inUJ_lemma {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : Formalism.REAL.inUJ ε M) : IsUnit M.det := by
  have hJ : (Formalism.REAL.Jm ε).det ≠ 0 := by
    unfold Formalism.REAL.Jm
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => by split_ifs <;> norm_num)
  rw [isUnit_iff_ne_zero]
  intro h0
  have h := congrArg Matrix.det (show Mᴴ * Formalism.REAL.Jm ε * M = Formalism.REAL.Jm ε from hM)
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at h
  exact hJ h.symm
end ConjugationHaarMap
end ReciprocityTheory.ChartRestriction.DS.Lap
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : HaarMapStatement := by
  intro k r ε P hC
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hC.1
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  have h2' : ∀ X : Mat k r, P⁻¹ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  let φ : Formalism.REAL.UJ ε → Mt k r := fun g => ((P⁻¹ * Formalism.MainNotions.S.umat g * P : Mat k r) : Mt k r)
  have hφ : IsClosedEmbedding φ := ConjugationHaarMap.phi_closedEmb ε P hd
  have hme : MeasurableEmbedding φ := hφ.measurableEmbedding
  show Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) ((Measure.haar : Measure (Formalism.REAL.UJ ε)).map φ)
  unfold Formalism.MainNotions.S.IsHaarOn
  refine ⟨hme.sigmaFinite_map, ?_, ?_, ?_⟩
  · rw [Ne, Measure.map_eq_zero_iff hme.measurable.aemeasurable]
    exact Measure.measure_univ_pos.mp (isOpen_univ.measure_pos _ Set.univ_nonempty)
  · rw [hme.map_apply]
    have hE : φ ⁻¹' {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)} = ∅ := by
      refine Set.subset_empty_iff.mp ?_
      intro g hg
      exact absurd (ConjugationHaarMap.phi_mem ε P hC (Formalism.MainNotions.S.umat g) g.2) hg
    rw [hE, measure_empty]
  · intro s hs
    have hsJ := ConjugationHaarMap.conj_mem ε P hC s hs
    let g₀ : Formalism.REAL.UJ ε := ⟨(P * s * P⁻¹).nonsingInvUnit (ConjugationHaarMap.det_unit_of_inUJ_lemma ε _ hsJ), hsJ⟩
    have hcl : Continuous (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) s) := continuous_const.matrix_mul continuous_id
    have hcomp : Formalism.QuantumDeterminants.lmulM s ∘ φ = φ ∘ (fun g => g₀ * g) := by
      funext g
      show s * (P⁻¹ * Formalism.MainNotions.S.umat g * P) = P⁻¹ * ((P * s * P⁻¹) * Formalism.MainNotions.S.umat g) * P
      simp only [Matrix.mul_assoc, h2']
    rw [Measure.map_map hcl.measurable hme.measurable, hcomp,
      ← Measure.map_map hme.measurable (continuous_mul_left g₀).measurable, map_mul_left_eq_self]
end ReciprocityTheory.ChartRestriction.DS.Lap
