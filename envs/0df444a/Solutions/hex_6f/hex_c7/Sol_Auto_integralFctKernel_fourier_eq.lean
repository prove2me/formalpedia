-- Prove2me | solution 1 for Auto.integralFctKernel_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:07.703224+00:00
-- url     : https://prove2.me/submissions/9cafc6cb-4d6a-43bd-bbf7-8e9b44c8cfc0

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_ea.hex_0c.Thm_Auto_aux_integralFctKernel_fourier_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ) :
    FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
      fun xi => ∫ t : ℝ in Icc (1 : ℝ) 2,
        FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 0) *
          FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 1) *
            ((t⁻¹ : ℝ) : ℂ) := by
  exact aux_integralFctKernel_fourier_eq psi
end Auto
