-- Prove2me | solution 1 for Auto.aux_rv_complexTwistedAverage_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:17:00.208641+00:00
-- url     : https://prove2.me/submissions/7179441a-5f0e-4d7a-98f7-ae85684fe162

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
namespace Auto
theorem _root_.solution {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℝ) (x : rteRealVector n) :
    complexTwistedAverage χ (fun i y ↦ (f i y : ℂ)) x =
      (Auto.rteTwistedAverage χ f x : ℂ) := by
  unfold complexTwistedAverage Auto.rteTwistedAverage
  calc
    (∫ s : ℝ, (χ s : ℂ) * ∏ i, (f i (x + s • coordinateAxis i) : ℂ)) =
        ∫ s : ℝ, ((χ s * ∏ i, f i (x + s • coordinateAxis i) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with s
      push_cast
      rfl
    _ = (∫ s : ℝ, χ s * ∏ i, f i (x + s • coordinateAxis i)) := by
      exact integral_ofReal
end Auto
