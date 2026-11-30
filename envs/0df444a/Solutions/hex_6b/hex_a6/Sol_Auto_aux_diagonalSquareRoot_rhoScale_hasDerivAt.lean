-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_rhoScale_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:40:26.278575+00:00
-- url     : https://prove2.me/submissions/71415353-f950-42e3-a658-a72b5a963bf4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_12.hex_0c.Thm_Auto_aux_sqrtGaussianDecayKernel_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (_hr : 0 < r) :
    HasDerivAt (aux_diagonalSquareRoot_rhoScale r)
      (r⁻¹ * deriv aux_sqrtGaussianDecayKernel (r⁻¹ * x) * r⁻¹) x := by
  unfold aux_diagonalSquareRoot_rhoScale
  have hbase : HasDerivAt aux_sqrtGaussianDecayKernel
      (deriv aux_sqrtGaussianDecayKernel (r⁻¹ * x)) (r⁻¹ * x) := by
    rw [(aux_sqrtGaussianDecayKernel_hasDerivAt (r⁻¹ * x)).deriv]
    exact aux_sqrtGaussianDecayKernel_hasDerivAt _
  simpa only [Function.comp_apply, mul_assoc] using
    (hbase.comp x (hasDerivAt_const_mul r⁻¹)).const_mul r⁻¹
end Auto
