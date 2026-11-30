-- Prove2me | solution 1 for Auto.aux_eLpNorm_one_integral_slice_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:30.885626+00:00
-- url     : https://prove2.me/submissions/2a75d256-03dc-49a4-99cb-94a9e9f0305e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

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
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    [SFinite μ] [SFinite ν] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : E × F → K} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun u : E => ∫ v, f (u, v) ∂ν) 1 μ ≤ eLpNorm f 1 (μ.prod ν) := by
  have hmeas : AEMeasurable (fun uv : E × F => ‖f uv‖ₑ) (μ.prod ν) :=
    hf.enorm
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
  calc
    (∫⁻ u : E, ‖∫ v, f (u, v) ∂ν‖ₑ ∂μ) ≤
        ∫⁻ u : E, (∫⁻ v : F, ‖f (u, v)‖ₑ ∂ν) ∂μ := by
      apply lintegral_mono
      intro u
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ uv : E × F, ‖f uv‖ₑ ∂(μ.prod ν) := by
      simpa using (lintegral_prod (fun uv : E × F => ‖f uv‖ₑ) hmeas).symm
end Auto
