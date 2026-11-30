-- Prove2me | solution 1 for Auto.aux_memW0_integrable_of_addHaar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:11.202949+00:00
-- url     : https://prove2.me/submissions/ec4a9cc0-81c4-4c63-b09e-627da8079a80

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f1.hex_13.Thm_Auto_aux_norm_le_wienerEnvelope
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup K] {f : E → K} (hf : MemW0 f) : Integrable f := by
  refine hf.2.mono hf.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (aux_wienerEnvelope_nonneg hf.1 zero_le_one x)] using
    aux_norm_le_wienerEnvelope hf.1 zero_le_one x
end Auto
