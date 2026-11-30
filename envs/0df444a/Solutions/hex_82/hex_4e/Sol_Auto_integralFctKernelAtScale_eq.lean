-- Prove2me | solution 1 for Auto.integralFctKernelAtScale_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:18.844741+00:00
-- url     : https://prove2.me/submissions/23f49236-7a8a-4b97-88f9-783092b257fa

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_a2.hex_85.Thm_Auto_aux_integralFctKernelAtScale_eq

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
    (s : ℝ) (hs : s ≠ 0) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctKernelAtScale s psi u =
      ∫ t : ℝ in Set.Icc 1 2,
        aux_bf_realRescaled (s * t) psi (u 0) *
          aux_bf_realRescaled (s * t) psi (u 1) * t⁻¹ :=
  aux_integralFctKernelAtScale_eq s hs psi u
end Auto
