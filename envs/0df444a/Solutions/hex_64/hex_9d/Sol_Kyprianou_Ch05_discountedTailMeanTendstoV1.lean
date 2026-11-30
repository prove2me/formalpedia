-- Prove2me | solution 1 for Kyprianou.Ch05.discountedTailMeanTendstoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:26:29.358848+00:00
-- url     : https://prove2.me/submissions/41b14403-9eac-4274-b040-c50b3adba68d

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_ba.hex_56.Thm_Kyprianou_Ch05_positiveTimeTailSupTendstoV1
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For random delays converging to zero, bounded discounted positive-time
tail payoffs converge in mean by dominated convergence. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (s : ℕ → Ω → ℝ≥0) (x : ℝ)
    (hs : ∀ᵐ w ∂P, Tendsto (fun n => s n w) atTop (𝓝 0))
    (hm : ∀ n, AEMeasurable (fun w =>
      ⨆ t : Ioi (s n w), if X t w = x then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P) :
    Tendsto (fun n => ∫⁻ w, ⨆ t : Ioi (s n w), if X t w = x then
      ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
      atTop (𝓝 (∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0), if X t w = x then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)) := by
  apply tendsto_lintegral_of_dominated_convergence' (fun _ => 1) hm
  · intro n
    apply Eventually.of_forall
    intro w
    apply iSup_le
    intro t
    split_ifs
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.1.2))
    · exact zero_le
  · simp
  · filter_upwards [hs] with w hw
    exact Kyprianou.Ch05.positiveTimeTailSupTendstoV1
      (fun t => if X t w = x then ENNReal.ofReal (Real.exp (-(t : ℝ))) else 0)
      (fun n => s n w) hw
