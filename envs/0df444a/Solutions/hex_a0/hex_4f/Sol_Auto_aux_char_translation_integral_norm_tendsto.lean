-- Prove2me | solution 1 for Auto.aux_char_translation_integral_norm_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:58.339717+00:00
-- url     : https://prove2.me/submissions/bb40099b-d905-4fd2-a297-121813188d0f

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d6.hex_02.Thm_Auto_aux_char_translation_integral_norm_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℝ}
    (hf : Integrable f) :
    Tendsto (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖) (nhds 0) (nhds 0) := by
  simpa using (aux_char_translation_integral_norm_continuous hf).tendsto 0
end Auto
