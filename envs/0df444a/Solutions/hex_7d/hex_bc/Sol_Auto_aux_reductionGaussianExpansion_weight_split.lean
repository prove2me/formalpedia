-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_weight_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:59.297679+00:00
-- url     : https://prove2.me/submissions/a46dedd9-e456-4e37-8e2f-1674741f54e9

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (m : Fin 2 → ℕ) :
    gaussianExpansionWeight m =
      Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 6) *
        Real.rpow 2 (-((m 1 : ℕ) : ℝ) / 6) := by
  unfold gaussianExpansionWeight
  calc
    Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 6) =
        Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 6 +
          -((m 1 : ℕ) : ℝ) / 6) := by
      congr 1
      push_cast
      ring
    _ = _ := Real.rpow_add (by norm_num) _ _
end Auto
