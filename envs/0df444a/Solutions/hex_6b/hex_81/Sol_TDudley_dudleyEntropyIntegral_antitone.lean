-- Prove2me | solution 1 for TDudley.dudleyEntropyIntegral_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:54.211683+00:00
-- url     : https://prove2.me/submissions/fd8c898d-7372-4114-aed3-831991ec4c1d

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α} {D : ℝ}
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
  dudleyEntropyIntegral T δ₂ D ≤ dudleyEntropyIntegral T δ₁ D := by
  unfold dudleyEntropyIntegral
  apply MeasureTheory.setIntegral_mono_set
  · set f : ℝ → ℝ := fun x => Real.sqrt (Real.log (subsetENetCard T x))
    have hf_antitone : AntitoneOn f (Set.Icc δ₁ D) := by
      intro x hx y hy hxy
      simp +zetaDelta
      by_cases h : subsetENetCard T y = 0 <;> by_cases h' : subsetENetCard T x = 0 <;> simp_all +decide
      · exact False.elim <| by
          simpa [h, h'] using
            subsetENetCard_antitoneOn_Ioc h_finite_cov
              ⟨by linarith [hx.1], by linarith [hx.2]⟩
              ⟨by linarith [hy.1], by linarith [hy.2]⟩
              hxy
      · exact Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (Nat.cast_le.mpr (subsetENetCard_antitoneOn_Ioc h_finite_cov ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy)))
    exact hf_antitone.integrableOn_isCompact isCompact_Icc
  · exact Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _
  · exact Filter.Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩
end TDudley
