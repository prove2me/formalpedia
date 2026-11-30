-- Prove2me | solution 1 for GlobalTheory.LatDom.lintegral_haarGL_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:34:34.833132+00:00
-- url     : https://prove2.me/submissions/677cb464-2f1a-4230-a4c7-d1f5790ee19b

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_LatDom_detNorm_mul
import Theorems.hex_31.hex_c2.Thm_GlobalTheory_LatDom_det_mulLin_real
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_LatDom_measurable_mul_left
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_LatDom_measurable_dens
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution (γ : MatInf E j) (hγ : 0 < detNorm E j γ) (F : MatInf E j → ENNReal)
    (hF : Measurable F) : ∫⁻ x, F (γ * x) ∂(haarGL E j) = ∫⁻ x, F x ∂(haarGL E j) := by
  have hd : 0 < detNorm E j γ ^ j := pow_pos hγ j
  haveI i1 : (volume : Measure (Fin j → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI i2 : (volume : Measure (Fin j → Fin j → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI i3 : (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)) (f := (mulLin γ).restrictScalars ℝ)
    (by rw [det_mulLin_real]; exact hd.ne')
  rw [det_mulLin_real, abs_of_pos (inv_pos.2 hd)] at hmap
  let vol : Measure (MatInf E j) := (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ))
  set ρ : MatInf E j → ENNReal := fun x => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) with hρ
  have hρm : Measurable ρ := measurable_dens
  have h1 : ∀ F : MatInf E j → ENNReal, Measurable F → ∫⁻ x, F x ∂(haarGL E j) =
      ∫⁻ x, ρ x * F x ∂vol := fun F hF =>
    lintegral_withDensity_eq_lintegral_mul _ hρm hF
  have h2 : ∀ x, ρ x = ENNReal.ofReal (detNorm E j γ ^ j) * ρ (γ * x) := by
    intro x
    simp only [hρ]
    rw [← ENNReal.ofReal_mul hd.le, detNorm_mul, ← mul_pow, mul_inv, mul_inv_cancel_left₀ hγ.ne']
  rw [h1 (fun x => F (γ * x)) (hF.comp (measurable_mul_left γ)), h1 _ hF]
  have h3 : ∫⁻ x, ρ (γ * x) * F (γ * x) ∂vol =
      ENNReal.ofReal (detNorm E j γ ^ j)⁻¹ *
        ∫⁻ x, ρ x * F x ∂vol := by
    have := lintegral_map (μ := (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)))
      (f := fun x : InfinitePlace E → Fin j → Fin j → ℂ => ρ x * F x)
      (g := (mulLin γ).restrictScalars ℝ) (hρm.mul hF) (measurable_mul_left γ)
    rw [hmap, lintegral_smul_measure] at this
    exact this.symm
  calc _ = ∫⁻ x, ENNReal.ofReal (detNorm E j γ ^ j) * (ρ (γ * x) * F (γ * x))
        ∂vol := by
        refine lintegral_congr fun x => ?_
        rw [← mul_assoc, ← h2]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3, ← mul_assoc, ← ENNReal.ofReal_mul hd.le,
          mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]
end GlobalTheory.LatDom
