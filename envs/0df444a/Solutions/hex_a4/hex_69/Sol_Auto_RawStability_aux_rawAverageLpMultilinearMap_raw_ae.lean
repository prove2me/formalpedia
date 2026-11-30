-- Prove2me | solution 1 for Auto.RawStability.aux_rawAverageLpMultilinearMap_raw_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:40.491025+00:00
-- url     : https://prove2.me/submissions/168afce3-9e90-48ff-905a-6d0e4ae5846f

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
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp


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
    {n : ℕ} (p : Fin n → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)]
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) :
    ((aux_rawAverageLpMultilinearMap p hsum h hh h_nonneg m :
      Lp ℂ 2 (volume : Measure (rteRealVector n))) : rteRealVector n → ℂ) =ᵐ[volume]
      complexTwistedAverage h (fun i x => m i x) := by
  have hmem : MemLp (complexTwistedAverage h (fun i x => m i x)) 2 volume :=
    aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
      (fun i => Lp.memLp (m i))
  unfold aux_rawAverageLpMultilinearMap
  change ↑↑(hmem.toLp _) =ᵐ[volume] _
  exact MemLp.coeFn_toLp hmem
end Auto.RawStability
