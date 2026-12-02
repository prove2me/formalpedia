-- Prove2me | solution 1 for UnitaryProducts.commute_specProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:41.910943+00:00
-- url     : https://prove2.me/submissions/4617d97f-d777-4bd5-90d3-2ea90492fc6d

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
public import Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj
public import Theorems.hex_d7.hex_91.Thm_UnitaryProducts_isDiag_eigenvectorBasis
public import Theorems.hex_53.hex_71.Thm_UnitaryProducts_toEuclideanCLM_injective
public import Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open Classical
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    Commute (specProj hA S) A := by
  refine toEuclideanCLM_injective fun v ↦ ?_
  rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    toEuclideanCLM_specProj]
  refine ext_basis hA.eigenvectorBasis fun j ↦ ?_
  rw [inner_proj, isDiag_eigenvectorBasis hA j, isDiag_eigenvectorBasis hA j, inner_proj]
  by_cases h : hA.eigenvalues j ∈ S <;> simp [h]
end UnitaryProducts
