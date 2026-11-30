-- Prove2me | solution 1 for Auto.aux_fourier_mul_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:26.726377+00:00
-- url     : https://prove2.me/submissions/1bc3e6f3-164a-47ab-a87a-838fe817323a

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (f : V → ℂ) (c : ℂ) (xi : V) :
    FourierTransform.fourier (fun u => f u * c) xi =
      FourierTransform.fourier f xi * c := by
  simp_rw [Real.fourier_eq']
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with u
  simp [smul_eq_mul, mul_assoc]
end Auto
