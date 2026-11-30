-- Prove2me | solution 1 for Auto.ennreal_energy_eq_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:28:58.908241+00:00
-- url     : https://prove2.me/submissions/b6aed5ed-9cf8-4e3b-ac2e-a1a5c1bee1d8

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
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) =
      ENNReal.ofReal (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) := by
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← enorm_eq_nnnorm, ← ofReal_norm]
    rw [ENNReal.ofReal_rpow_of_nonneg]
    · exact norm_nonneg _
    · exact hr
  · intro j _
    exact Real.rpow_nonneg (norm_nonneg _) _
end Auto
