-- Prove2me | solution 1 for Auto.RawStability.aux_rawAverageLpCMLM_raw_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:14:26.404403+00:00
-- url     : https://prove2.me/submissions/1d8ba06e-9efc-4fd7-ae30-0b5435221c87

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_a4.hex_69.Thm_Auto_RawStability_aux_rawAverageLpMultilinearMap_raw_ae

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {n : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) :
    ((aux_rawAverageLpCMLM p hp_top hsum h hh h_nonneg m :
      Lp ℂ 2 (volume : Measure (rteRealVector n))) : rteRealVector n → ℂ) =ᵐ[volume]
      complexTwistedAverage h (fun i x => m i x) := by
  change ((aux_rawAverageLpMultilinearMap p hsum h hh h_nonneg m :
    Lp ℂ 2 (volume : Measure (rteRealVector n))) : rteRealVector n → ℂ) =ᵐ[volume] _
  exact aux_rawAverageLpMultilinearMap_raw_ae p hsum h hh h_nonneg m
end Auto.RawStability
