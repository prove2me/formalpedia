-- Prove2me | solution 1 for Auto.fourierInv_schwartzMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:35:33.728743+00:00
-- url     : https://prove2.me/submissions/23090b8d-cf50-439a-9e78-e8a04c43b9c1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
namespace Auto
theorem _root_.solution (a b : 𝓢(V, ℂ)) :
    𝓕⁻ (schwartzMul a b)
      = SchwartzMap.convolution (mul ℂ ℂ) (𝓕⁻ a) (𝓕⁻ b) := by
  have hprod : schwartzMul a b
      = 𝓕 (SchwartzMap.convolution (mul ℂ ℂ) (𝓕⁻ a) (𝓕⁻ b)) := by
    rw [schwartzMul, SchwartzMap.fourier_convolution,
      FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq]
  rw [hprod, FourierTransform.fourierInv_fourier_eq]
end Auto
