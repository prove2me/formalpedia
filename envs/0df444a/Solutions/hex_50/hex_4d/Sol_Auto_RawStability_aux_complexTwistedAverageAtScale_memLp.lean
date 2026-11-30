-- Prove2me | solution 1 for Auto.RawStability.aux_complexTwistedAverageAtScale_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:29:22.875409+00:00
-- url     : https://prove2.me/submissions/722520b7-8523-43f2-98a5-77279393a6f5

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
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume)
    {t : ℝ} (ht : 0 < t) :
    MemLp (complexTwistedAverageAtScale t unitIntervalKernel f) 2 volume := by
  unfold complexTwistedAverageAtScale
  exact aux_complexTwistedAverage_memLp_of_nonneg p hsum
    (scaleKernel t unitIntervalKernel) (aux_scaleKernel_unitInterval_integrable ht)
    (aux_scaleKernel_unitInterval_nonneg ht) f hf
end Auto.RawStability
