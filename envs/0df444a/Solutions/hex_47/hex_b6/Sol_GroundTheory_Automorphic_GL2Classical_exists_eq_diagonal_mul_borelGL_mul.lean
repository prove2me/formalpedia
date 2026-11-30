-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_eq_diagonal_mul_borelGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:07.214282+00:00
-- url     : https://prove2.me/submissions/4f30b53f-300c-445d-8ce9-f8a1cd2da3d4

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Theorems.hex_df.hex_aa.Thm_GroundTheory_Automorphic_GL2Classical_ideleModule_eq_realPart_of_mem
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_9e.hex_1f.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_zero
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_3f.hex_17.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_realPart_mul_finEmb
import Theorems.hex_52.hex_8c.Thm_GroundTheory_Automorphic_GL2Classical_unipAdele_add
import Theorems.hex_0c.hex_e3.Thm_GroundTheory_Automorphic_GL2Classical_unipMatrix_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_75.hex_2b.Thm_GroundTheory_Automorphic_Reduction_adeleAbs_units
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Automorphic_Reduction_isUnit_apply_self_of_mem_adelicBorel
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_da.hex_13.Thm_GroundTheory_Global_RationalIdeles_mulMap_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
open RationalIdeles
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {b : AdelicGL ℚ 2} (hb : b ∈ adelicBorel) :
    ∃ (δ : GL (Fin 2) ℚ) (z : ℍ) (r : ℝ) (hr : (r : ℂ) ≠ 0),
      z.im = adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 0) /
        adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 1) ∧
      ∃ w ∈ integralFiniteGL ℚ 2,
        b = diagonal ℚ 2 δ * realEmb (borelGL z * kGL (r : ℂ) hr) * finEmb ℚ 2 w := by
  have hb10 : (b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 0 = 0 := hb (show (0 : Fin 2) < 1 by decide)
  set A := (isUnit_apply_self_of_mem_adelicBorel hb 0).unit with hAdef
  set D := (isUnit_apply_self_of_mem_adelicBorel hb 1).unit with hDdef
  have hA0 : (A : 𝔸[ℚ]) = (b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 0 := IsUnit.unit_spec _
  have hD0 : (D : 𝔸[ℚ]) = (b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 1 := IsUnit.unit_spec _
  obtain ⟨⟨qa, ua⟩, hA⟩ := mulMap_bijective.2 A
  obtain ⟨⟨qd, ud⟩, hD⟩ := mulMap_bijective.2 D
  rw [mulMap_apply] at hA hD
  have hua := mem_positiveSubgroup.1 ua.2
  have hud := mem_positiveSubgroup.1 ud.2
  set c : IdeleGroup ℚ := IdeleGroup.diagonal ℚ qa * (ud : IdeleGroup ℚ) with hc
  set y : 𝔸[ℚ] := (b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 1 * ((c⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ]) with hy
  obtain ⟨s, hs⟩ := exists_sub_mem_integralFiniteAdeles y.2
  set t : 𝔸[ℚ] := y - algebraMap ℚ 𝔸[ℚ] s with ht
  have ht2 : t.2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := hs
  set P : AdelicGL ℚ 2 := unipAdele t * diagUnits 2 ![(ua : IdeleGroup ℚ), (ud : IdeleGroup ℚ)] with hP
  set δ : GL (Fin 2) ℚ := diagUnits 2 ![qa, qd] * unipGL (n := 2) (r := 1) (fun _ => s) with hδ
  have hcc : (c : 𝔸[ℚ]) * ((c⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ]) = 1 := Units.mul_inv c
  have hcv : (c : 𝔸[ℚ]) = algebraMap ℚ 𝔸[ℚ] qa * ((ud : IdeleGroup ℚ) : 𝔸[ℚ]) := by
    rw [hc, Units.val_mul, IdeleGroup.coe_diagonal]
  have hbP : b = diagonal ℚ 2 δ * P := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [hP, hδ, Matrix.mul_apply, Fin.sum_univ_two, AdelicGLn.diagonal_apply, unipAdele,
        unipGL, unipMatrix_apply]
    · rw [← hA0, ← hA, Units.val_mul, IdeleGroup.coe_diagonal]
    · rw [ht, hy]
      linear_combination (-((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 1)) * hcc +
        ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 1 * ((c⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ])) * hcv
    · exact hb10
    · rw [← hD0, ← hD, Units.val_mul, IdeleGroup.coe_diagonal]

  have hPe : (P : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) = !![((ua : IdeleGroup ℚ) : 𝔸[ℚ]),
      t * ((ud : IdeleGroup ℚ) : 𝔸[ℚ]); 0, ((ud : IdeleGroup ℚ) : 𝔸[ℚ])] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hP, Matrix.mul_apply, Fin.sum_univ_two, unipAdele, unipGL, unipMatrix_apply]
  have hPinv : P⁻¹ = diagUnits 2 ![(ua : IdeleGroup ℚ)⁻¹, (ud : IdeleGroup ℚ)⁻¹] * unipAdele (-t) := by
    have hu : (unipAdele t)⁻¹ = unipAdele (-t) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← unipAdele_add, add_neg_cancel]
      exact unipGL_zero
    have hd : (diagUnits 2 ![(ua : IdeleGroup ℚ), (ud : IdeleGroup ℚ)])⁻¹ =
        diagUnits 2 ![(ua : IdeleGroup ℚ)⁻¹, (ud : IdeleGroup ℚ)⁻¹] := by
      rw [← map_inv]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hP, _root_.mul_inv_rev, hu, hd]
  have hPie : ((P⁻¹ : AdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) =
      !![(((ua : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ]),
        (((ua : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ]) * -t;
        0, (((ud : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ])] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, unipAdele, unipGL, unipMatrix_apply]
  set ra : ℝ := (RationalIdeles.realPart (ua : IdeleGroup ℚ) : ℝ) with hra
  set rd : ℝ := (RationalIdeles.realPart (ud : IdeleGroup ℚ) : ℝ) with hrd
  have hra0 : 0 < ra := hua.2
  have hrd0 : 0 < rd := hud.2
  set x : ℝ := realEquiv t.1 with hx
  have hzpos : 0 < ((x : ℂ) + ((ra / rd : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_zero, zero_add, mul_one]
    positivity
  set z : ℍ := ⟨(x : ℂ) + ((ra / rd : ℝ) : ℂ) * Complex.I, hzpos⟩ with hz
  have hzim : z.im = ra / rd := by
    change ((x : ℂ) + ((ra / rd : ℝ) : ℂ) * Complex.I).im = _
    simp
  have hzre : z.re = x := by
    change ((x : ℂ) + ((ra / rd : ℝ) : ℂ) * Complex.I).re = _
    simp
  have hr : ((rd : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrd0.ne'
  have hreal : realPart P = borelGL z * kGL (rd : ℂ) hr := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    have e : ∀ i j, (realPart P : Matrix (Fin 2) (Fin 2) ℝ) i j =
        realEquiv (((P : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) i j).1) := fun _ _ => rfl
    rw [e, hPe, Units.val_mul, coe_borelGL, coe_kGL, hzim, hzre]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hra, coe_realPart]
    · rfl
    · rw [hrd, coe_realPart]
  have hint : ∀ u : IdeleGroup ℚ, u ∈ standardOpenSubgroup ℚ →
      (u : 𝔸[ℚ]).2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := fun u hu =>
    mem_integralFiniteAdeles.2 fun v => ((mem_standardOpenSubgroup ℚ).1 hu v).1
  have hw : (prodEquiv ℚ 2 P).2 ∈ integralFiniteGL ℚ 2 := by
    rw [mem_integralFiniteGL_iff]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [AdelicGLn.prodEquiv_apply_snd, hPe]
      fin_cases i <;> fin_cases j
      · exact hint _ hua.1
      · show t.2 * ((ud : IdeleGroup ℚ) : 𝔸[ℚ]).2 ∈ _
        exact Subring.mul_mem _ ht2 (hint _ hud.1)
      · show (0 : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ _
        exact Subring.zero_mem _
      · exact hint _ hud.1
    · have h1 : ((((ua : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ])).2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ :=
        hint _ (inv_mem hua.1)
      have h2 : ((((ud : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ])).2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ :=
        hint _ (inv_mem hud.1)
      have h3 : ((((ua : IdeleGroup ℚ)⁻¹ : IdeleGroup ℚ) : 𝔸[ℚ]) * -t).2 ∈
          integralFiniteAdeles (𝓞 ℚ) ℚ :=
        Subring.mul_mem _ h1 (Subring.neg_mem _ ht2)
      have h4 : (0 : 𝔸[ℚ]).2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := Subring.zero_mem _
      have e : ((prodEquiv ℚ 2 P).2)⁻¹ = (prodEquiv ℚ 2 P⁻¹).2 := by
        rw [map_inv, Prod.snd_inv]
      rw [e, AdelicGLn.prodEquiv_apply_snd, hPie]
      fin_cases i <;> fin_cases j
      · exact h1
      · exact h3
      · exact h4
      · exact h2
  refine ⟨δ, z, rd, hr, ?_, (prodEquiv ℚ 2 P).2, hw, ?_⟩
  · rw [hzim, ← hA0, ← hD0, adeleAbs_units, adeleAbs_units, ← hA, ← hD, map_mul, map_mul,
      ideleModule_diagonal, ideleModule_diagonal, one_mul, one_mul,
      ideleModule_eq_realPart_of_mem ua.2, ideleModule_eq_realPart_of_mem ud.2]
  · rw [hbP, ← hreal, mul_assoc, realEmb_realPart_mul_finEmb]
end GroundTheory.Automorphic.GL2Classical
