-- Prove2me | solution 1 for Auto.aux_integralFctFourierKernelSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:55:48.234132+00:00
-- url     : https://prove2.me/submissions/5a428ccc-756a-45a0-9268-869ef107ce16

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
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctFourierKernelSchwartz psi hsupp u =
      aux_integralFctFourierKernel psi u := rfl
end Auto
