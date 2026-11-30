-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integral_comp_finUnitsAt_mul_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:23:44.419961+00:00
-- url     : https://prove2.me/submissions/5b682ea4-a40e-4eb9-9860-ed5bf243ff03

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_b9.hex_76.Thm_GroundTheory_Automorphic_GodementSection_measurable_finUnitsAt
import Theorems.hex_18.hex_36.Thm_GroundTheory_Automorphic_GodementSection_measurableSet_intUnitsAtS
import Theorems.hex_9d.hex_53.Thm_GroundTheory_Automorphic_GodementSection_awayImageS_apply
import Theorems.hex_ac.hex_98.Thm_GroundTheory_Automorphic_GodementSection_awayImageS_eq_smul
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {g : (FiniteAdeleRing (𝓞 K) K)ˣ → ℝ≥0}
    (hg : Measurable g) (hinv : ∀ a b, g (finUnitsSingle S a * b) = g b)
    (hgi : Integrable ((finUnitsAt S ⁻¹' intUnitsAtS S).indicator fun b ↦ (g b : ℝ))
      (finiteIdeleMeasure K))
    {F : ((v : S) → (v.1.adicCompletion K)ˣ) → ℂ} (hF : Integrable F (multHaarS S)) :
    Integrable (fun b ↦ F (finUnitsAt S b) * ((g b : ℝ) : ℂ)) (finiteIdeleMeasure K) ∧
      ∫ b, F (finUnitsAt S b) * ((g b : ℝ) : ℂ) ∂finiteIdeleMeasure K =
        (∫ a, F a ∂multHaarS S) *
          ((∫ b, (finUnitsAt S ⁻¹' intUnitsAtS S).indicator (fun b ↦ (g b : ℝ)) b
            ∂finiteIdeleMeasure K : ℝ) : ℂ) := by
  set gE : (FiniteAdeleRing (𝓞 K) K)ˣ → ℝ≥0∞ := fun b ↦ (g b : ℝ≥0∞) with hgE
  set I : ℝ := ∫ b, (finUnitsAt S ⁻¹' intUnitsAtS S).indicator (fun b ↦ (g b : ℝ)) b
    ∂finiteIdeleMeasure K with hI
  have hinvE : ∀ a b, gE (finUnitsSingle S a * b) = gE b := fun a b ↦ by simp only [hgE, hinv]
  have hcI : awayImageS S gE (intUnitsAtS S) = ENNReal.ofReal I := by
    rw [awayImageS_apply gE (measurableSet_intUnitsAtS S), hI,
      ofReal_integral_eq_lintegral_ofReal hgi
        (Eventually.of_forall fun b ↦ Set.indicator_nonneg (fun b _ ↦ (g b).2) b)]
    congr 1
    funext b
    classical
    simp only [Set.indicator_apply, hgE]
    split_ifs
    · exact (ENNReal.ofReal_coe_nnreal).symm
    · exact ENNReal.ofReal_zero.symm
  have hc : awayImageS S gE (intUnitsAtS S) ≠ ∞ := by rw [hcI]; exact ENNReal.ofReal_ne_top
  have e := awayImageS_eq_smul hinvE hc
  rw [hcI] at e
  have hmap : Measure.map (finUnitsAt S) ((finiteIdeleMeasure K).withDensity gE) =
      ENNReal.ofReal I • multHaarS S := e
  have hFm : AEStronglyMeasurable F
      (Measure.map (finUnitsAt S) ((finiteIdeleMeasure K).withDensity gE)) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.smul_measure _
  have hpt : ∀ b, F (finUnitsAt S b) * ((g b : ℝ) : ℂ) = g b • F (finUnitsAt S b) := fun b ↦ by
    rw [NNReal.smul_def, Complex.real_smul, mul_comm]
  simp_rw [hpt]
  constructor
  · rw [← integrable_withDensity_iff_integrable_smul hg]
    have : Integrable F (Measure.map (finUnitsAt S) ((finiteIdeleMeasure K).withDensity gE)) := by
      rw [hmap]
      exact hF.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hFm (measurable_finUnitsAt S).aemeasurable).1 this
  · rw [← integral_withDensity_eq_integral_smul hg,
      ← integral_map (measurable_finUnitsAt S).aemeasurable hFm, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (hI ▸ integral_nonneg fun b ↦ Set.indicator_nonneg (fun b _ ↦ (g b).2) b),
      Complex.real_smul, mul_comm]
end GroundTheory.Automorphic.GodementSection
