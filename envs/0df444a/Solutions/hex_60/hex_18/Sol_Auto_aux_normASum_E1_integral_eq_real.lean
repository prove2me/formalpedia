-- Prove2me | solution 1 for Auto.aux_normASum_E1_integral_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:30.265526+00:00
-- url     : https://prove2.me/submissions/6804c95b-14c4-4abe-af85-21d8a0915357

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_7a.hex_dd.Thm_Auto_aux_normASum_E1_to_real_measurePreserving
public import Theorems.hex_d3.hex_cc.Thm_Auto_aux_normASum_E1_to_real_measurableEmbedding

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ → ℝ) :
    (∫ s : EuclideanSpace ℝ (Fin 1), g (s 0)) = ∫ t : ℝ, g t := by
  exact aux_normASum_E1_to_real_measurePreserving.integral_comp
    aux_normASum_E1_to_real_measurableEmbedding g
end Auto
