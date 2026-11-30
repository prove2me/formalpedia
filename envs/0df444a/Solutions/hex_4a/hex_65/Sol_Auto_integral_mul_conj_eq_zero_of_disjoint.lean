-- Prove2me | solution 1 for Auto.integral_mul_conj_eq_zero_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:37:38.300135+00:00
-- url     : https://prove2.me/submissions/9d5e35ac-aa22-4e12-ae99-607f40159af1

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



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
theorem _root_.solution (u v : 𝓢(V, ℂ))
    (hdisj : Disjoint (Function.support fun ξ : V ↦ (𝓕 u) ξ)
      (Function.support fun ξ : V ↦ (𝓕 v) ξ)) :
    ∫ x, u x * (starRingEnd ℂ) (v x) = 0 := by
  have hpl := SchwartzMap.integral_inner_fourier_fourier v u
  have hzero : ∀ ξ : V, (inner ℂ ((𝓕 v) ξ) ((𝓕 u) ξ) : ℂ) = 0 := by
    intro ξ
    by_cases h : (𝓕 u) ξ = 0
    · simp [h]
    · have hu : ξ ∈ Function.support fun ξ : V ↦ (𝓕 u) ξ := h
      have hv : (𝓕 v) ξ = 0 := by
        by_contra hv
        exact Set.disjoint_left.mp hdisj hu hv
      simp [hv]
  rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero] at hpl
  have hres : (∫ x, (inner ℂ (v x) (u x) : ℂ)) = 0 := hpl.symm
  rw [← hres]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only []
  rw [RCLike.inner_apply]
end Auto
