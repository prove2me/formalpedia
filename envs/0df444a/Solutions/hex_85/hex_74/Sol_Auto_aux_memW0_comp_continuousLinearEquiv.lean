-- Prove2me | solution 1 for Auto.aux_memW0_comp_continuousLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:35:39.162117+00:00
-- url     : https://prove2.me/submissions/343f8cab-a7d4-4256-bcee-3567af6f6742

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_97.hex_52.Thm_Auto_MemW0_aux_comp_continuousLinearEquiv_between_of_integrable_radius
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_49.hex_14.Thm_Auto_MemW0_aux_integrable_envelope
public import Theorems.hex_f9.hex_33.Thm_P2M_Auto_aux_integrable_wienerEnvelope_of_integrable__1e1fced5a7d3


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E F K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ProperSpace F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup K] {f : F → K} (hf : MemW0 f) (e : E ≃L[ℝ] F) :
    MemW0 (f ∘ e) := by
  apply hf.aux_comp_continuousLinearEquiv_between_of_integrable_radius e
  exact aux_integrable_wienerEnvelope_of_integrable' hf.aux_continuous zero_lt_one
    (norm_nonneg e.toContinuousLinearMap) hf.aux_integrable_envelope
end Auto
