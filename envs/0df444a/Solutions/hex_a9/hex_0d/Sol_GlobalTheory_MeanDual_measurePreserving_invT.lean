-- Prove2me | solution 1 for GlobalTheory.MeanDual.measurePreserving_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:45.014249+00:00
-- url     : https://prove2.me/submissions/462c9328-2f08-4047-a3a4-c68a460ac3d3

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_MeanDual_measurePreserving_of_fderiv
import Theorems.hex_25.hex_a2.Thm_GlobalTheory_MeanDual_abs_det_transp
import Theorems.hex_42.hex_ae.Thm_GlobalTheory_MeanDual_hasFDerivAt_inv
import Theorems.hex_6a.hex_a0.Thm_GlobalTheory_MeanDual_isAddHaarMeasure_volume
import Theorems.hex_47.hex_57.Thm_GlobalTheory_MeanDual_measurable_invT
import Theorems.hex_65.hex_78.Thm_GlobalTheory_MeanDual_detNorm_invT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_06.hex_17.Thm_GlobalTheory_MeanDual_detNorm_invT_pos_iff
import Theorems.hex_59.hex_8d.Thm_GlobalTheory_MeanDual_detNorm_pos_iff
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_MeanDual_invT_invT
import Theorems.hex_99.hex_9d.Thm_GlobalTheory_MeanDual_measurableSet_detNorm_pos
import Theorems.hex_be.hex_0a.Thm_GlobalTheory_T_det_matrix_sandwich_linear_map
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.MeanDual
theorem _root_.solution :
    MeasurePreserving (invT E j) ((haarGL E j).restrict {g | 0 < detNorm E j g})
      ((haarGL E j).restrict {g | 0 < detNorm E j g}) := by
  let L := fun x : InfinitePlace E → Fin j → Fin j → ℂ => LinearMap.toContinuousLinearMap
    (sandwich (fun w => -(Matrix.of (x w))⁻¹) fun w => (Matrix.of (x w))⁻¹)
  let T := LinearMap.toContinuousLinearMap (transp (InfinitePlace E) j)
  haveI := isAddHaarMeasure_volume (InfinitePlace E) j
  refine measurePreserving_of_fderiv (V := InfinitePlace E → Fin j → Fin j → ℂ) volume _
    (measurableSet_detNorm_pos E j) _ (measurable_invT E j) (fun x => T.comp (L x)) ?_ ?_ ?_ _ ?_
  · intro x hx
    have h1 : HasFDerivAt (fun (g : InfinitePlace E → Fin j → Fin j → ℂ) w a b => (Matrix.of (g w))⁻¹ a b)
        (L x) x := by
      rw [hasFDerivAt_pi']
      intro w
      obtain ⟨M, hM, hd⟩ := hasFDerivAt_inv (x w) ((detNorm_pos_iff E j x).1 hx w)
      have := hd.comp x (hasFDerivAt_apply (𝕜 := ℝ) w x)
      refine this.congr_fderiv ?_
      ext1 h
      exact Matrix.of.injective (hM (h w))
    exact T.hasFDerivAt.comp x h1
  · intro x hx y hy hxy
    rw [← invT_invT E j hx, hxy, invT_invT E j hy]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (detNorm_invT_pos_iff E j x).2 hx
    · intro hy
      exact ⟨invT E j y, (detNorm_invT_pos_iff E j y).2 hy, invT_invT E j hy⟩
  · intro x hx
    have hx' : 0 < detNorm E j x := hx
    have hdet : |(T.comp (L x)).det| = ((detNorm E j x)⁻¹ * (detNorm E j x)⁻¹) ^ j := by
      change |LinearMap.det ((transp (InfinitePlace E) j).comp
        (sandwich (fun w => -(Matrix.of (x w))⁻¹) fun w => (Matrix.of (x w))⁻¹))| = _
      rw [LinearMap.det_comp, abs_mul, abs_det_transp,
        one_mul, GlobalTheory.T.det_matrix_sandwich_linear_map _ _ _ _ _ fun _ _ => rfl, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
      simp [detNorm, Finset.prod_pow, Matrix.det_neg, Finset.prod_mul_distrib, mul_pow]
    have hm := detNorm_invT E j x
    rw [hdet]
    refine (congrArg (fun t : ℝ => _ * ENNReal.ofReal (t⁻¹ ^ j)) hm).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    field_simp
end GlobalTheory.MeanDual
