-- Prove2me | solution 1 for Auto.integralFctKernelSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:51.002725+00:00
-- url     : https://prove2.me/submissions/545d7c15-807e-4749-9bd9-d7aa98a9bca5

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_5b.hex_b5.Thm_Auto_aux_integralFctFourierKernelSchwartz_apply
public import Theorems.hex_1c.hex_a3.Thm_Auto_aux_integralFctKernel_continuous
public import Theorems.hex_89.hex_19.Thm_Auto_aux_integralFctKernel_integrable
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
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    integralFctKernelSchwartz psi hsupp u = integralFctKernel (fun x => psi x) u := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun u =>
    (integralFctKernel (fun x => psi x) u : ℂ)
  let H : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
    aux_integralFctFourierKernelSchwartz psi hsupp
  have hH : (H : EuclideanSpace ℝ (Fin 2) → ℂ) = FourierTransform.fourier f := by
    funext xi
    exact (aux_integralFctKernel_fourier_eq psi).symm ▸
      (aux_integralFctFourierKernelSchwartz_apply psi hsupp xi)
  have hhatint : Integrable (FourierTransform.fourier f) := by
    rw [← hH]
    exact H.integrable
  have hinv := (aux_integralFctKernel_continuous psi).fourierInv_fourier_eq
    (aux_integralFctKernel_integrable psi) hhatint
  have hcomplex : FourierTransform.fourierInv H u = f u := by
    rw [SchwartzMap.fourierInv_coe, hH]
    exact congrFun hinv u
  rw [integralFctKernelSchwartz, SchwartzMap.postcompCLM_apply]
  simpa [f] using congrArg Complex.re hcomplex
end Auto
