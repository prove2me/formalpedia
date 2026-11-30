-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.constant_eq_zero_of_cyclicMonomial_mem_filtration_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:37:04.834086+00:00
-- url     : https://prove2.me/submissions/b592836b-503d-47ad-ad93-67f8a8cc0147

import Definitions.hex_f1.hex_88.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_InfinityAction
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.FieldTheory.RatFunc.Valuation
import Definitions.hex_96.hex_ea.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_InfinityLattice
import Theorems.hex_b0.hex_08.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_constant_eq_zero_of_eq_infinityUniformizer_mul
import Theorems.hex_03.hex_28.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_splittingCyclicBasis_repr_cyclicMonomial
import Theorems.hex_b7.hex_f8.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_mem_infinityUniformizerMultiple_iff
import Theorems.hex_db.hex_cc.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_splittingCyclicBasis_repr_eq_zero_of_mem_filtration
import Theorems.hex_14.hex_bb.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CongruenceLifting_residueTransvectionSpecial_coe
import Theorems.hex_01.hex_c2.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_buildingCompactCyclicSemidirectHom_apply
import Theorems.hex_a7.hex_cb.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_buildingGeneratorNeighborAtEquiv_apply
import Theorems.hex_01.hex_5b.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_buildingLatticeVertexMap_one
import Theorems.hex_b2.hex_f4.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_cartwrightStegerNormUnit_coe
import Theorems.hex_db.hex_16.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_constantUnitMatrixHom_apply
import Theorems.hex_31.hex_9c.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_constantUnitMatrix_val
import Theorems.hex_32.hex_bc.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_frobeniusPowerEquiv_apply
import Theorems.hex_28.hex_2a.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_indexConstantGL_coe
import Theorems.hex_87.hex_5a.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_indexCyclicGeneratorGL_coe
import Theorems.hex_7e.hex_0d.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_infinityConjugationCorrectionSum_bound_zero
import Theorems.hex_d3.hex_e5.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_infinityCyclicCoefficient_rank
import Theorems.hex_9b.hex_aa.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_infinityCyclicCoefficient_zero
import Theorems.hex_44.hex_d3.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_residueBGL_coe
import Theorems.hex_2a.hex_ba.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_residueConstantGL_coe
import Theorems.hex_d6.hex_bb.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_residueXAdjoinRootEquiv_root
import Theorems.hex_77.hex_82.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_residueYAdjoinRootEquiv_root
import Theorems.hex_db.hex_e2.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_HeckeFunction_star_fundamentalHeckeFunction_rankFour_one
import Theorems.hex_51.hex_e5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_HeckeFunction_star_fundamentalHeckeFunction_rankFour_three
import Theorems.hex_a6.hex_68.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_HeckeFunction_star_fundamentalHeckeFunction_rankFour_two
import Theorems.hex_38.hex_aa.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_HeckeFunction_star_fundamentalHeckeFunction_rankThree_one
import Theorems.hex_dc.hex_10.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_HeckeFunction_star_fundamentalHeckeFunction_rankThree_two
import Theorems.hex_77.hex_b5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_coe_uniformizerUnit
import Theorems.hex_fc.hex_21.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_diagonalGeneralLinear_apply
import Theorems.hex_0b.hex_09.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourFundamentalHeckeAlgEquiv_apply
import Theorems.hex_75.hex_2d.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourSecondCompoundGeneralLinear_inv_val
import Theorems.hex_4a.hex_ce.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankThreeFundamentalHeckeAlgEquiv_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.CongruenceLifting.residueTransvectionSpecial_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.buildingCompactCyclicSemidirectHom_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.buildingGeneratorNeighborAtEquiv_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.buildingLatticeVertexMap_one
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.cartwrightStegerNormUnit_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrixHom_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrix_val
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.frobeniusPowerEquiv_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.indexConstantGL_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.indexCyclicGeneratorGL_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.infinityConjugationCorrectionSum_bound_zero
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.infinityCyclicCoefficient_rank
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.infinityCyclicCoefficient_zero
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueBGL_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueConstantGL_coe
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueXAdjoinRootEquiv_root
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueYAdjoinRootEquiv_root
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.star_fundamentalHeckeFunction_rankFour_one
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.star_fundamentalHeckeFunction_rankFour_three
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.star_fundamentalHeckeFunction_rankFour_two
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.star_fundamentalHeckeFunction_rankThree_one
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.HeckeFunction.star_fundamentalHeckeFunction_rankThree_two
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.coe_uniformizerUnit
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourFundamentalHeckeAlgEquiv_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourSecondCompoundGeneralLinear_inv_val
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankThreeFundamentalHeckeAlgEquiv_apply



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
attribute [local instance] QEC.Coding.HighDimensionalExpander.CartwrightSteger._p2m_local_instance_a53544448f_18
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (c : ConstantExtension P r)
    (k : Fin r.matrixRank)
    (hmem : constantMatrix P r c * cyclicGeneratorMatrix P r ^ (k : ℕ) ∈
      InfinityCyclicFiltration P r (k : ℕ) ⊔
        InfinityUniformizerMultiple P r) :
    c = 0 := by
  rw [Submodule.mem_sup] at hmem
  obtain ⟨A, hA, B, hB, hAB⟩ := hmem
  obtain ⟨Y, hYL, hBY⟩ :=
    (mem_infinityUniformizerMultiple_iff P r B).mp hB
  let YL : InfinityCyclicLattice P r := ⟨Y, hYL⟩
  apply (constantBasis P r).repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  let p : Fin r.matrixRank × Fin r.matrixRank := (i, k)
  have hAcoord : (splittingCyclicBasis P r).repr A p = 0 :=
    splittingCyclicBasis_repr_eq_zero_of_mem_filtration
      P r (k : ℕ) A hA p (by simp [p])
  have hAcoord' : (splittingCyclicBasis P r).coord p A = 0 := by
    simpa only [Module.Basis.coord_apply] using hAcoord
  have hcoord :
      (splittingCyclicBasis P r).coord p
          (constantMatrix P r c * cyclicGeneratorMatrix P r ^ (k : ℕ)) =
        (splittingCyclicBasis P r).coord p B := by
    calc
      _ = (splittingCyclicBasis P r).coord p (A + B) := by rw [hAB]
      _ = (splittingCyclicBasis P r).coord p A +
          (splittingCyclicBasis P r).coord p B := by rw [map_add]
      _ = _ := by rw [hAcoord', zero_add]
  have hXcoord : (splittingCyclicBasis P r).coord p
      (constantMatrix P r c * cyclicGeneratorMatrix P r ^ (k : ℕ)) =
      algebraMap (BaseField P) (SplittingFunctionField P r)
        ((constantBasis P r).repr c i) := by
    simpa only [Module.Basis.coord_apply, p, ↓reduceIte] using
      splittingCyclicBasis_repr_cyclicMonomial P r c k p
  rw [hXcoord] at hcoord
  rw [hBY] at hcoord
  change _ = (splittingCyclicBasis P r).coord p
      ((infinityUniformizer P r : SplittingFunctionField P r) • Y) at hcoord
  rw [map_smul] at hcoord
  have hYcoord : (splittingCyclicBasis P r).coord p Y =
      algebraMap (InfinityCoefficientRing P r)
        (SplittingFunctionField P r) ((infinityCyclicBasis P r).repr YL p) := by
    simpa only [Module.Basis.coord_apply] using
      splittingCyclicBasis_repr_coe P r YL p
  rw [hYcoord] at hcoord
  change _ = (infinityUniformizer P r : SplittingFunctionField P r) *
      algebraMap (InfinityCoefficientRing P r)
        (SplittingFunctionField P r) ((infinityCyclicBasis P r).repr YL p) at hcoord
  have hz := constant_eq_zero_of_eq_infinityUniformizer_mul P r
    (algebraMap (BaseField P) (ConstantExtension P r)
      ((constantBasis P r).repr c i))
    ((infinityCyclicBasis P r).repr YL p) (by
      change (algebraMap (ConstantExtension P r) (SplittingFunctionField P r))
          ((algebraMap (BaseField P) (ConstantExtension P r))
            ((constantBasis P r).repr c i)) = _
      rw [← IsScalarTower.algebraMap_apply]
      exact hcoord)
  exact (algebraMap (BaseField P) (ConstantExtension P r)).injective
    (by simpa using hz)
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
