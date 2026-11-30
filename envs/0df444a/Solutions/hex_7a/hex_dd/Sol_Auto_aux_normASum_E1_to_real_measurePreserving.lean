-- Prove2me | solution 1 for Auto.aux_normASum_E1_to_real_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:34:28.289951+00:00
-- url     : https://prove2.me/submissions/2d90793f-f77f-4aed-a68a-9063c5e76832

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    MeasurePreserving (fun s : EuclideanSpace ℝ (Fin 1) => s 0) volume volume := by
  let e0 : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := WithLp.ofLp
  let e1 : (Fin 1 → ℝ) → ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he0 : MeasurePreserving e0 volume volume := by
    simpa [e0] using (PiLp.volume_preserving_ofLp (Fin 1))
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))
  have h := he1.comp he0
  simpa [e0, e1, Function.comp_def] using h
end Auto
