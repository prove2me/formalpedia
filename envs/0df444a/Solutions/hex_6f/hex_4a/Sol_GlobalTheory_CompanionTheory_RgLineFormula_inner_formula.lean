-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgLineFormula.inner_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:09.443629+00:00
-- url     : https://prove2.me/submissions/b5eb564c-3e27-44c5-a5fd-3665e394cd6b

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
import Theorems.hex_ff.hex_7b.Thm_GlobalTheory_CompanionTheory_RgLineFormula_measurable_slab
import Theorems.hex_52.hex_03.Thm_GlobalTheory_CompanionTheory_RgLineFormula_lintegral_slab
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgLineFormula
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
namespace GlobalTheory.CompanionTheory.RgLineFormula
theorem _root_.solution (μM : Measure G) [SFinite μM] (S P : Set G) (a : ℝ → G) (δ : G → ℝ≥0∞) (T : G → ℝ) (ρ : ℝ)
    (ha : Measurable a) (hδ : Measurable δ) (hT : Measurable T) (hadd : ∀ s t, a (s + t) = a s * a t)
    (hinv : ∀ t, μM.map (· * a t) = μM)
    (hmod : ∀ m ∈ S, ∀ t, δ (m * a t) = δ m * ENNReal.ofReal (Real.exp (2 * ρ * t)))
    (htime : ∀ x ∈ P, ∀ t, T (x * a t) = T x + t)
    (F : G → ℝ≥0∞) (hF : Measurable F) (u : G) (hS : ∀ᵐ m ∂μM, m ∈ S) (hP : ∀ᵐ m ∂μM, u * m ∈ P) :
    ∫⁻ m, δ m * (slab (T (u * m)) * ∫⁻ t : ℝ, F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))) ∂μM =
      ∫⁻ m, δ m * F (u * m) ∂μM := by
  have hEm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hsl : Measurable fun m : G => slab (T (u * m)) :=
    measurable_slab.comp (hT.comp (measurable_const_mul u))
  have ha0 : a 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact (mul_eq_left.mp h.symm)
  have hEinv : ∀ t : ℝ, ENNReal.ofReal (Real.exp (2 * ρ * -t)) * ENNReal.ofReal (Real.exp (2 * ρ * t)) = 1 := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have step1 : ∫⁻ m, δ m * (slab (T (u * m)) *
        ∫⁻ t : ℝ, F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))) ∂μM
      = ∫⁻ m, (∫⁻ t : ℝ, δ m * (slab (T (u * m)) *
        (F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))))) ∂μM := by
    refine lintegral_congr fun m => ?_
    have hm : Measurable fun t : ℝ => F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
      (hF.comp (measurable_const.mul ha)).mul hEm
    rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
  have hH : Measurable (Function.uncurry fun (m : G) (t : ℝ) => δ m * (slab (T (u * m)) *
        (F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))))) :=
    (hδ.comp measurable_fst).mul ((hsl.comp measurable_fst).mul
      ((hF.comp (((measurable_const_mul u).comp measurable_fst).mul (ha.comp measurable_snd))).mul
        (hEm.comp measurable_snd)))
  have hK : Measurable (Function.uncurry fun (m : G) (t : ℝ) => δ m * (F (u * m) * slab (T (u * m) - t))) :=
    (hδ.comp measurable_fst).mul ((hF.comp ((measurable_const_mul u).comp measurable_fst)).mul
      (measurable_slab.comp ((hT.comp ((measurable_const_mul u).comp measurable_fst)).sub measurable_snd)))
  have step2 : ∀ t : ℝ, ∫⁻ m, δ m * (slab (T (u * m)) *
        (F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)))) ∂μM
      = ∫⁻ m, δ m * (F (u * m) * slab (T (u * m) - t)) ∂μM := by
    intro t
    have hg : Measurable fun m : G => δ m * (slab (T (u * m)) *
        (F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)))) :=
      hδ.mul (hsl.mul ((hF.comp ((measurable_const_mul u).mul_const (a t))).mul measurable_const))
    conv_lhs => rw [← hinv (-t)]
    rw [lintegral_map hg (measurable_mul_const (a (-t)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hS, hP] with m hm hp
    have e1 := hmod m hm (-t)
    have e2 := htime (u * m) hp (-t)
    have e3 : u * (m * a (-t)) * a t = u * m := by
      rw [mul_assoc, mul_assoc, ← hadd, neg_add_cancel, ha0, mul_one]
    rw [e1, e3, ← mul_assoc u m, e2, ← sub_eq_add_neg]
    calc δ m * ENNReal.ofReal (Real.exp (2 * ρ * -t)) *
          (slab (T (u * m) - t) * (F (u * m) * ENNReal.ofReal (Real.exp (2 * ρ * t))))
        = δ m * (F (u * m) * slab (T (u * m) - t)) *
          (ENNReal.ofReal (Real.exp (2 * ρ * -t)) * ENNReal.ofReal (Real.exp (2 * ρ * t))) := by ring
      _ = δ m * (F (u * m) * slab (T (u * m) - t)) := by rw [hEinv, mul_one]
  rw [step1, lintegral_lintegral_swap hH.aemeasurable]
  simp_rw [step2]
  rw [← lintegral_lintegral_swap hK.aemeasurable]
  refine lintegral_congr fun m => ?_
  have hs : Measurable fun t : ℝ => slab (T (u * m) - t) :=
    measurable_slab.comp (measurable_const.sub measurable_id)
  rw [lintegral_const_mul _ (hs.const_mul _), lintegral_const_mul _ hs, lintegral_slab, mul_one]
end GlobalTheory.CompanionTheory.RgLineFormula
