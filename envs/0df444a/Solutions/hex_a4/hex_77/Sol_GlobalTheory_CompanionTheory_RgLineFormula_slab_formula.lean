-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgLineFormula.slab_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:12.564876+00:00
-- url     : https://prove2.me/submissions/15da64b9-93f4-46c2-9fe9-019de7bf40a2

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
import Theorems.hex_ff.hex_7b.Thm_GlobalTheory_CompanionTheory_RgLineFormula_measurable_slab
import Theorems.hex_6f.hex_4a.Thm_GlobalTheory_CompanionTheory_RgLineFormula_inner_formula
import Theorems.hex_be.hex_60.Thm_GlobalTheory_CompanionTheory_RgLineFormula_ae_mul_mem
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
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
theorem _root_.solution (Q : Subgroup G) (hQ : MeasurableSet (Q : Set G)) (ν : Measure Q) (μN μM : Measure G) [SFinite μN]
    [SFinite μM] (S : Set G) (a : ℝ → G) (δ : G → ℝ≥0∞) (T : G → ℝ) (ρ : ℝ)
    (ha : Measurable a) (hδ : Measurable δ) (hT : Measurable T) (hadd : ∀ s t, a (s + t) = a s * a t)
    (hinv : ∀ t, μM.map (· * a t) = μM)
    (hmod : ∀ m ∈ S, ∀ t, δ (m * a t) = δ m * ENNReal.ofReal (Real.exp (2 * ρ * t)))
    (hδ0 : ∀ m ∈ S, δ m ≠ 0) (hS : ∀ᵐ m ∂μM, m ∈ S)
    (htime : ∀ x ∈ Q, ∀ t, T (x * a t) = T x + t)
    (c : ℝ≥0∞) (hc0 : c ≠ 0)
    (hc : ∀ F : G → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(ν.map Subtype.val) = c * ∫⁻ u, ∫⁻ m, δ m * F (u * m) ∂μM ∂μN)
    (F : G → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in {x : Q | T x ∈ Set.Ico 0 1},
        (∫⁻ t : ℝ, F ((x : G) * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))) ∂ν =
      c * ∫⁻ u, ∫⁻ m, δ m * F (u * m) ∂μM ∂μN := by
  have hEm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hg : Measurable fun y : G => ∫⁻ t : ℝ, F (y * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
    Measurable.lintegral_prod_right
      (f := fun (y : G) (t : ℝ) => F (y * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)))
      ((hF.comp (measurable_fst.mul (ha.comp measurable_snd))).mul (hEm.comp measurable_snd))
  have hG : Measurable fun y : G =>
      slab (T y) * ∫⁻ t : ℝ, F (y * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
    (measurable_slab.comp hT).mul hg
  have hset : MeasurableSet {x : Q | T x ∈ Set.Ico (0 : ℝ) 1} :=
    (hT.comp measurable_subtype_coe) measurableSet_Ico
  have e1 : ∫⁻ x in {x : Q | T x ∈ Set.Ico 0 1},
        (∫⁻ t : ℝ, F ((x : G) * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))) ∂ν
      = ∫⁻ y, slab (T y) * (∫⁻ t : ℝ, F (y * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t)))
          ∂(ν.map Subtype.val) := by
    rw [lintegral_map hG measurable_subtype_coe, ← lintegral_indicator hset]
    refine lintegral_congr fun x => ?_
    by_cases hx : T x ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem (show x ∈ {x : Q | T x ∈ Set.Ico (0 : ℝ) 1} from hx)]
      simp [slab, hx]
    · rw [Set.indicator_of_notMem (show x ∉ {x : Q | T x ∈ Set.Ico (0 : ℝ) 1} from hx)]
      simp [slab, hx]
  rw [e1, hc _ hG]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mul_mem Q hQ ν μN μM S δ hδ hδ0 hS c hc0 hc] with u hu
  exact inner_formula μM S (Q : Set G) a δ T ρ ha hδ hT hadd hinv hmod htime F hF u hS hu
end GlobalTheory.CompanionTheory.RgLineFormula
