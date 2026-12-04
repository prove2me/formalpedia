-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.map_vecMul_adelicBorel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:14.453596+00:00
-- url     : https://prove2.me/submissions/dfba07ef-6def-45e0-8f54-f8dddd4376bf

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Theorems.hex_1d.hex_85.Thm_GroundTheory_Automorphic_Adele2_measurePreserving_shear
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Automorphic_Reduction_isUnit_apply_self_of_mem_adelicBorel
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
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
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_c4.hex_d3.Thm_GroundTheory_Global_map_smul_adeleMeasure
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {b : GL (Fin 2) 𝔸[K]}
    (hb : b ∈ (adelicBorel : Subgroup (AdelicGLn.AdelicGL K 2))) :
    (adeleMeasure2 K).map (fun x => x ᵥ* (b : Matrix (Fin 2) (Fin 2) 𝔸[K])) =
      ENNReal.ofReal ((IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det b) : ℝ))⁻¹ •
        adeleMeasure2 K := by
  set M : Matrix (Fin 2) (Fin 2) 𝔸[K] := ↑b
  have h10 : M 1 0 = 0 := hb (show (0 : Fin 2) < 1 by decide)
  set A : IdeleGroup K := (isUnit_apply_self_of_mem_adelicBorel hb 0).unit
  set D : IdeleGroup K := (isUnit_apply_self_of_mem_adelicBorel hb 1).unit
  have hA : (A : 𝔸[K]) = M 0 0 := IsUnit.unit_spec _
  have hD : (D : 𝔸[K]) = M 1 1 := IsUnit.unit_spec _
  have hdet : Matrix.GeneralLinearGroup.det b = A * D := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, hA, hD]
    show M.det = _
    rw [det_fin_two, h10, mul_zero, sub_zero]
  set t : 𝔸[K] := ((A⁻¹ : IdeleGroup K) : 𝔸[K]) * M 0 1
  set e := (MeasurableEquiv.finTwoArrow : (Fin 2 → 𝔸[K]) ≃ᵐ 𝔸[K] × 𝔸[K])
  have he : MeasurePreserving e (adeleMeasure2 K) ((adeleMeasure K).prod (adeleMeasure K)) :=
    measurePreserving_finTwoArrow (adeleMeasure K)
  set diag : 𝔸[K] × 𝔸[K] → 𝔸[K] × 𝔸[K] := Prod.map (fun y => A • y) (fun y => D • y)
  set shear : 𝔸[K] × 𝔸[K] → 𝔸[K] × 𝔸[K] := fun p => (p.1, p.1 * t + p.2)
  have hfun : (fun x : Fin 2 → 𝔸[K] => x ᵥ* M) = e.symm ∘ shear ∘ diag ∘ e := by
    funext x
    have hAA : M 0 0 * ((A⁻¹ : IdeleGroup K) : 𝔸[K]) = 1 := by
      rw [← hA, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext j
    fin_cases j
    · simp [e, diag, shear, vecMul, dotProduct, Fin.sum_univ_two, h10, Units.smul_def, hA,
        MeasurableEquiv.finTwoArrow_symm_apply, MeasurableEquiv.finTwoArrow_apply]
      ring
    · simp [e, diag, shear, t, vecMul, dotProduct, Fin.sum_univ_two, Units.smul_def, hA, hD,
        MeasurableEquiv.finTwoArrow_symm_apply, MeasurableEquiv.finTwoArrow_apply]
      linear_combination (-(x 0 * M 0 1)) * hAA
  have hsm : ∀ a : IdeleGroup K, Measurable fun y : 𝔸[K] => a • y := fun a =>
    (Homeomorph.smul a).continuous.measurable
  have hdiag : Measurable diag := (hsm A).prodMap (hsm D)
  have hshear : Measurable shear := (measurePreserving_shear t).measurable
  have hmapdiag : ((adeleMeasure K).prod (adeleMeasure K)).map diag =
      (ENNReal.ofReal ((IdeleGroup.ideleModule K A : ℝ))⁻¹ *
        ENNReal.ofReal ((IdeleGroup.ideleModule K D : ℝ))⁻¹) •
        (adeleMeasure K).prod (adeleMeasure K) := by
    rw [← map_prod_map _ _ (hsm A) (hsm D), map_smul_adeleMeasure, map_smul_adeleMeasure,
      prod_smul_left, prod_smul_right, smul_smul]
  have hconst : ENNReal.ofReal ((IdeleGroup.ideleModule K A : ℝ))⁻¹ *
      ENNReal.ofReal ((IdeleGroup.ideleModule K D : ℝ))⁻¹ =
      ENNReal.ofReal ((IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det b) : ℝ))⁻¹ := by
    rw [hdet, map_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 (IdeleGroup.ideleModule K A).2.le),
      ← mul_inv]
    rfl
  rw [hfun, ← map_map e.symm.measurable (hshear.comp (hdiag.comp e.measurable)),
    ← map_map hshear (hdiag.comp e.measurable), ← map_map hdiag e.measurable, he.map_eq,
    hmapdiag, Measure.map_smul, (measurePreserving_shear t).map_eq, Measure.map_smul,
    he.symm.map_eq, hconst]
end GroundTheory.Automorphic.Adele2
