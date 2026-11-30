-- Prove2me | solution 1 for Auto.aux_leftBumpOne_twistedAverageAtScale_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:09.568543+00:00
-- url     : https://prove2.me/submissions/b1eb3d15-6869-436b-8db2-c705063bae98

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_49.hex_b3.Thm_Auto_aux_twistedAverage_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (t : ℝ) :
    twistedAverageAtScale t (-phi) (fun i y ↦ f i y) =
      -twistedAverageAtScale t phi (fun i y ↦ f i y) := by
  unfold twistedAverageAtScale
  unfold aux_twistedAverageAtScale aux_twistedAverage
  have hkernel : (fun s : ℝ ↦ t⁻¹ * (-phi) (t⁻¹ * s)) =
      -(fun s : ℝ ↦ t⁻¹ * phi (t⁻¹ * s)) := by
    funext s
    change t⁻¹ * (-(phi (t⁻¹ * s))) = -(t⁻¹ * phi (t⁻¹ * s))
    ring
  rw [hkernel]
  exact aux_twistedAverage_neg f _
end Auto
