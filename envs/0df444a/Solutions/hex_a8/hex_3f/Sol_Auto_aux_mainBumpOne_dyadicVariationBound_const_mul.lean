-- Prove2me | solution 1 for Auto.aux_mainBumpOne_dyadicVariationBound_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:27.33264+00:00
-- url     : https://prove2.me/submissions/6b51a788-7910-49c4-99b4-b4b772fc51d3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_9c.hex_a7.Thm_Auto_aux_mainBumpOne_dyadicJumpEnergy_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (c : ℝ) (hc : 0 ≤ c) (A : ℝ) (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hA : aux_dyadicVariationBound A chi f) :
    aux_dyadicVariationBound (c ^ 2 * A) (fun x => c * chi x) f := by
  intro J hJ k
  calc
    aux_dyadicJumpEnergy (fun x => c * chi x) f J k =
        ENNReal.ofReal (c ^ 2) * aux_dyadicJumpEnergy chi f J k :=
      aux_mainBumpOne_dyadicJumpEnergy_const_mul c hc chi f J k
    _ ≤ ENNReal.ofReal (c ^ 2) *
        (ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) :=
      mul_le_mul_of_nonneg_left (hA J hJ k) bot_le
    _ = ENNReal.ofReal (c ^ 2 * A) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      rw [ENNReal.ofReal_mul (sq_nonneg c)]
      ring
end Auto
