-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integral_finiteAdele_local_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:33.671465+00:00
-- url     : https://prove2.me/submissions/42104bcc-3c91-46bd-a075-34f311806318

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_fb.hex_68.Thm_GroundTheory_Automorphic_GodementSection_measurable_adeleAtS
import Theorems.hex_77.hex_5b.Thm_GroundTheory_Automorphic_GodementSection_apply_adeleSingleS_add
import Theorems.hex_5a.hex_00.Thm_GroundTheory_Automorphic_GodementSection_measurableSet_intS
import Theorems.hex_ac.hex_e8.Thm_GroundTheory_Automorphic_GodementSection_integral_comp_adeleAtS_mul_nnreal
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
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
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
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
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise ValuativeRel
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {F : ((v : S) → v.1.adicCompletion K) → ℂ}
    (hF : Integrable F (haarS S)) {G : FiniteAdeleRing (𝓞 K) K → ℂ} (hGm : Measurable G)
    (hG : ∀ x x', (∀ w ∉ S, x w = x' w) → G x = G x')
    (hGi : Integrable ((adeleAtS S ⁻¹' intS S).indicator G) (finiteAdeleMeasure K)) :
    Integrable (fun x ↦ F (adeleAtS S x) * G x) (finiteAdeleMeasure K) ∧
      ∫ x, F (adeleAtS S x) * G x ∂finiteAdeleMeasure K =
        (∫ a, F a ∂haarS S) *
          ∫ x, (adeleAtS S ⁻¹' intS S).indicator G x ∂finiteAdeleMeasure K := by
  set U := adeleAtS S ⁻¹' intS S with hUdef
  have hUm : MeasurableSet U := measurable_adeleAtS S (measurableSet_intS S)
  have key : ∀ p : ℂ → ℝ, Measurable p → (∀ z, |p z| ≤ ‖z‖) →
      Integrable (U.indicator fun x ↦ (((p (G x)).toNNReal : ℝ))) (finiteAdeleMeasure K) ∧
      Integrable (fun x ↦ F (adeleAtS S x) * (((p (G x)).toNNReal : ℝ) : ℂ)) (finiteAdeleMeasure K) ∧
      ∫ x, F (adeleAtS S x) * (((p (G x)).toNNReal : ℝ) : ℂ) ∂finiteAdeleMeasure K =
        (∫ a, F a ∂haarS S) *
          ((∫ x, U.indicator (fun x ↦ (((p (G x)).toNNReal : ℝ))) x ∂finiteAdeleMeasure K : ℝ) : ℂ) := by
    intro p hp hpz
    have hgm : Measurable fun x ↦ (p (G x)).toNNReal := (hp.comp hGm).real_toNNReal
    have hinv : ∀ a x, (p (G (adeleSingleS S a + x))).toNNReal = (p (G x)).toNNReal :=
      fun a x ↦ by rw [apply_adeleSingleS_add S hG a x]
    have hgi : Integrable (U.indicator fun x ↦ (((p (G x)).toNNReal : ℝ))) (finiteAdeleMeasure K) := by
      refine hGi.norm.mono' ((measurable_coe_nnreal_real.comp hgm).indicator hUm).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      classical
      simp only [Set.indicator_apply]
      split_ifs
      · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
        exact max_le ((le_abs_self _).trans (hpz _)) (norm_nonneg _)
      · simp
    obtain ⟨h1, h2⟩ := integral_comp_adeleAtS_mul_nnreal hgm hinv hgi hF
    exact ⟨hgi, h1, h2⟩
  obtain ⟨i1, j1, e1⟩ := key (fun z ↦ z.re) Complex.measurable_re fun z ↦ Complex.abs_re_le_norm z
  obtain ⟨i2, j2, e2⟩ := key (fun z ↦ -z.re) Complex.measurable_re.neg fun z ↦ by
    rw [abs_neg]; exact Complex.abs_re_le_norm z
  obtain ⟨i3, j3, e3⟩ := key (fun z ↦ z.im) Complex.measurable_im fun z ↦ Complex.abs_im_le_norm z
  obtain ⟨i4, j4, e4⟩ := key (fun z ↦ -z.im) Complex.measurable_im.neg fun z ↦ by
    rw [abs_neg]; exact Complex.abs_im_le_norm z
  have hsplit : ∀ z : ℂ, z = ((((z.re).toNNReal : ℝ) - ((-z.re).toNNReal : ℝ) : ℝ) : ℂ) +
      ((((z.im).toNNReal : ℝ) - ((-z.im).toNNReal : ℝ) : ℝ) : ℂ) * Complex.I := fun z ↦ by
    simp only [Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
    exact (Complex.re_add_im z).symm
  have hL : ∀ x, F (adeleAtS S x) * G x =
      (F (adeleAtS S x) * ((((G x).re).toNNReal : ℝ) : ℂ) -
        F (adeleAtS S x) * (((-(G x).re).toNNReal : ℝ) : ℂ)) +
      (F (adeleAtS S x) * ((((G x).im).toNNReal : ℝ) : ℂ) -
        F (adeleAtS S x) * (((-(G x).im).toNNReal : ℝ) : ℂ)) * Complex.I := fun x ↦ by
    conv_lhs => rw [hsplit (G x)]
    push_cast
    ring
  have hR : ∀ x, U.indicator G x =
      (((U.indicator (fun x ↦ (((G x).re).toNNReal : ℝ)) x -
        U.indicator (fun x ↦ ((-(G x).re).toNNReal : ℝ)) x : ℝ) : ℂ)) +
      (((U.indicator (fun x ↦ (((G x).im).toNNReal : ℝ)) x -
        U.indicator (fun x ↦ ((-(G x).im).toNNReal : ℝ)) x : ℝ) : ℂ)) * Complex.I := fun x ↦ by
    classical
    simp only [Set.indicator_apply]
    split_ifs
    · exact hsplit (G x)
    · simp
  set f1 := fun x ↦ F (adeleAtS S x) * ((((G x).re).toNNReal : ℝ) : ℂ)
  set f2 := fun x ↦ F (adeleAtS S x) * (((-(G x).re).toNNReal : ℝ) : ℂ)
  set f3 := fun x ↦ F (adeleAtS S x) * ((((G x).im).toNNReal : ℝ) : ℂ)
  set f4 := fun x ↦ F (adeleAtS S x) * (((-(G x).im).toNNReal : ℝ) : ℂ)
  set r1 := U.indicator (fun x ↦ (((G x).re).toNNReal : ℝ))
  set r2 := U.indicator (fun x ↦ ((-(G x).re).toNNReal : ℝ))
  set r3 := U.indicator (fun x ↦ (((G x).im).toNNReal : ℝ))
  set r4 := U.indicator (fun x ↦ ((-(G x).im).toNNReal : ℝ))
  have k12 : Integrable (fun x ↦ f1 x - f2 x) (finiteAdeleMeasure K) := j1.sub j2
  have k34 : Integrable (fun x ↦ (f3 x - f4 x) * Complex.I) (finiteAdeleMeasure K) :=
    (j3.sub j4).mul_const _
  have l12 : Integrable (fun x ↦ ((r1 x - r2 x : ℝ) : ℂ)) (finiteAdeleMeasure K) := (i1.sub i2).ofReal
  have l34 : Integrable (fun x ↦ ((r3 x - r4 x : ℝ) : ℂ) * Complex.I) (finiteAdeleMeasure K) :=
    (i3.sub i4).ofReal.mul_const _
  have hL' : (fun x ↦ F (adeleAtS S x) * G x) = fun x ↦ (f1 x - f2 x) + (f3 x - f4 x) * Complex.I :=
    funext hL
  have hR' : U.indicator G = fun x ↦ ((r1 x - r2 x : ℝ) : ℂ) + ((r3 x - r4 x : ℝ) : ℂ) * Complex.I :=
    funext hR
  refine ⟨?_, ?_⟩
  · rw [hL']
    exact k12.add k34
  · rw [hL', hR', integral_add k12 k34, integral_add l12 l34, integral_sub j1 j2, integral_mul_const,
      integral_sub j3 j4, e1, e2, e3, e4, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, integral_sub i1 i2, integral_sub i3 i4]
    push_cast
    ring
end GroundTheory.Automorphic.GodementSection
