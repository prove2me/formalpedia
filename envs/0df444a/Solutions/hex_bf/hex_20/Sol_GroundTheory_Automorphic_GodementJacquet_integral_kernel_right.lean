-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_kernel_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:43:42.757536+00:00
-- url     : https://prove2.me/submissions/a2529b73-81e9-44a4-95c3-94517950dfde

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Theorems.hex_a3.hex_f7.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_exists_bound_kernel__ae260dec74d4
import Theorems.hex_5d.hex_21.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul_detPow
import Theorems.hex_2b.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_enorm_detPow_natCast
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_53.hex_81.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_lintegral_weight_lt_top
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_a7.hex_5a.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_detPow
import Theorems.hex_e7.hex_bd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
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
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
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
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [NeZero m] {α : ℂ} {c : GL (Fin m) F → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hc : IsCentralCoeff m α c) (μ : Measure (GL (Fin m) F))
    [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {Φ Ψ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) (hΨ : IsSchwartzBruhat Ψ)
    {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖)
    {κ : ℝ≥0} (hκint : ∀ f : Matrix (Fin m) (Fin m) F → ℂ,
      ∫ g, f (g : Matrix (Fin m) (Fin m) F) * detPow g (m : ℂ) ∂μ =
        (κ : ℝ) • ∫ X, f X ∂matrixMeasure (n := Fin m) (LocalField.selfDualMeasure ψ))
    (hκlint : ∀ f : Matrix (Fin m) (Fin m) F → ℝ≥0∞, Measurable f →
      ∫⁻ g, f (g : Matrix (Fin m) (Fin m) F) * (detModulusPow g : ℝ≥0∞) ∂μ =
        κ * ∫⁻ X, f X ∂matrixMeasure (n := Fin m) (LocalField.selfDualMeasure ψ)) :
    ∫ g, Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s *
        (∫ h, localMatrixFourier ψ Ψ (h : Matrix (Fin m) (Fin m) F) * detPow h (m - s) *
          c (g * h⁻¹) ∂μ) ∂μ =
      ∫ y, detPow y s * c y * ((κ : ℝ) • ∫ X, Φ ((y : Matrix (Fin m) (Fin m) F) * X) *
        localMatrixFourier ψ Ψ X ∂matrixMeasure (n := Fin m)
          (LocalField.selfDualMeasure ψ)) ∂μ := by
  have : μ.IsMulRightInvariant := Measures.isMulRightInvariant_GL F m μ
  set M := matrixMeasure (n := Fin m) (LocalField.selfDualMeasure ψ)
  set Ψh := localMatrixFourier ψ Ψ with hΨhdef
  have hΨh : IsSchwartzBruhat Ψh := hΨ.localMatrixFourier hψ hψ1
  set F₂ : GL (Fin m) F × GL (Fin m) F → ℂ := fun p =>
    Φ (p.1 : Matrix (Fin m) (Fin m) F) * detPow p.1 s *
      (Ψh (p.2 : Matrix (Fin m) (Fin m) F) * detPow p.2 (m - s)) * c (p.1 * p.2⁻¹) with hF₂
  have hT : MeasurePreserving (shearRight (GL (Fin m) F)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_mul_prod μ μ
  have hTe : MeasurableEmbedding (shearRight (GL (Fin m) F)) := (shearRight _).measurableEmbedding
  have hF₂T : ∀ p : GL (Fin m) F × GL (Fin m) F, F₂ (shearRight _ p) =
      (Φ ((p.1 : Matrix (Fin m) (Fin m) F) * (p.2 : Matrix (Fin m) (Fin m) F)) *
        Ψh (p.2 : Matrix (Fin m) (Fin m) F) * detPow p.2 (m : ℂ)) * (detPow p.1 s * c p.1) := by
    intro p
    simp only [hF₂, shearRight, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mul_inv_cancel_right,
      Units.val_mul, detPow_mul]
    have hadd := detPow_mul_detPow p.2 s ((m : ℂ) - s)
    rw [add_sub_cancel] at hadd
    rw [← hadd]
    ring
  have hcontT : Continuous (F₂ ∘ shearRight (GL (Fin m) F)) := by
    have : (F₂ ∘ shearRight (GL (Fin m) F)) = fun p => (Φ ((p.1 : Matrix (Fin m) (Fin m) F) *
        (p.2 : Matrix (Fin m) (Fin m) F)) * Ψh (p.2 : Matrix (Fin m) (Fin m) F) *
        detPow p.2 (m : ℂ)) * (detPow p.1 s * c p.1) := funext hF₂T
    rw [this]
    exact (((hΦ.1.continuous.comp ((Units.continuous_val.comp continuous_fst).mul
        (Units.continuous_val.comp continuous_snd))).mul
      (hΨh.1.continuous.comp (Units.continuous_val.comp continuous_snd))).mul
      ((continuous_detPow _).comp continuous_snd)).mul
      (((continuous_detPow _).comp continuous_fst).mul (hc.continuous.comp continuous_fst))
  obtain ⟨B₂, hB₂, hbound⟩ := exists_bound_kernel₂ hΦ hΨh (LocalField.selfDualMeasure ψ)
  have hlint : ∫⁻ p, ‖(F₂ ∘ shearRight (GL (Fin m) F)) p‖ₑ ∂(μ.prod μ) < ∞ := by
    rw [lintegral_prod _ hcontT.enorm.measurable.aemeasurable]
    have hin : ∀ y : GL (Fin m) F, ∫⁻ h, ‖(F₂ ∘ shearRight (GL (Fin m) F)) (y, h)‖ₑ ∂μ =
        ‖c y * detPow y s‖ₑ * (κ * ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψh X‖ₑ ∂M) := by
      intro y
      have e1 : ∀ h : GL (Fin m) F, ‖(F₂ ∘ shearRight (GL (Fin m) F)) (y, h)‖ₑ =
          ‖Φ ((y : Matrix (Fin m) (Fin m) F) * (h : Matrix (Fin m) (Fin m) F)) *
            Ψh (h : Matrix (Fin m) (Fin m) F)‖ₑ * (detModulusPow h : ℝ≥0∞) *
            ‖c y * detPow y s‖ₑ := fun h => by
        rw [Function.comp_apply, hF₂T, enorm_mul, enorm_mul, enorm_detPow_natCast,
          mul_comm (detPow y s)]
      simp only [e1]
      rw [lintegral_mul_const' _ _ enorm_ne_top,
        hκlint (fun X => ‖Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψh X‖ₑ)
        (((hΦ.1.continuous.comp (continuous_const.mul continuous_id)).mul
          hΨh.1.continuous).enorm.measurable)]
      ring
    simp only [hin]
    exact hc.lintegral_weight_lt_top μ (J := fun y => κ * ∫⁻ X, ‖Φ ((y : Matrix (Fin m) (Fin m) F) *
      X) * Ψh X‖ₑ ∂M) (B := κ * B₂)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hB₂) (fun y => by
        rw [mul_assoc]
        gcongr
        exact hbound y) hs hs'
  have hF₂Ti : Integrable (F₂ ∘ shearRight (GL (Fin m) F)) (μ.prod μ) :=
    ⟨hcontT.aestronglyMeasurable, hlint⟩
  have hF₂i : Integrable F₂ (μ.prod μ) := (hT.integrable_comp_emb hTe).1 hF₂Ti
  calc ∫ g, Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s *
        (∫ h, Ψh (h : Matrix (Fin m) (Fin m) F) * detPow h (m - s) * c (g * h⁻¹) ∂μ) ∂μ
      = ∫ g, ∫ h, F₂ (g, h) ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only [hF₂]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only
        ring
    _ = ∫ p, F₂ p ∂(μ.prod μ) := (integral_prod F₂ hF₂i).symm
    _ = ∫ p, F₂ (shearRight (GL (Fin m) F) p) ∂(μ.prod μ) := (hT.integral_comp hTe F₂).symm
    _ = ∫ y, ∫ h, F₂ (shearRight (GL (Fin m) F) (y, h)) ∂μ ∂μ := integral_prod _ hF₂Ti
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hF₂T]
        rw [integral_mul_const, hκint (fun X => Φ ((y : Matrix (Fin m) (Fin m) F) * X) * Ψh X)]
        ring
end GroundTheory.Automorphic.GodementJacquet
