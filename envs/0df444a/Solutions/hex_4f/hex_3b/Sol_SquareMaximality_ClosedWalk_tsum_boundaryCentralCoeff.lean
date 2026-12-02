-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tsum_boundaryCentralCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:01.915985+00:00
-- url     : https://prove2.me/submissions/e339d946-a8b0-4248-b04b-8801155210d6

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_00.hex_c7.Thm_SquareMaximality_ClosedWalk_summable_boundaryCentralCoeff
import Theorems.hex_91.hex_4b.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma centralLogGenerating_eq_mul_tsum (t : ℝ) :
    centralLogGenerating t =
      t * ∑' n : ℕ, boundaryCentralCoeff n * t ^ n := by
  rw [centralLogGenerating, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∑' n : ℕ, boundaryCentralCoeff n) = centralLogClosedForm 1 := by
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    summable_boundaryCentralCoeff.hasSum.tendsto_sum_nat
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left inf_le_left
  have hgen : Tendsto centralLogGenerating (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, boundaryCentralCoeff n)) := by
    have hmul := hid.mul habel
    have heq : (fun t : ℝ ↦ t * ∑' n : ℕ, boundaryCentralCoeff n * t ^ n) =ᶠ[𝓝[<] 1]
        centralLogGenerating := by
      filter_upwards with t
      exact (centralLogGenerating_eq_mul_tsum t).symm
    simpa only [one_mul] using hmul.congr' heq
  have hopen : centralLogGenerating =ᶠ[𝓝[<] 1] centralLogClosedForm := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact centralLogGenerating_eq_closedForm (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)
  have hclosed : Tendsto centralLogClosedForm (𝓝[<] 1)
      (𝓝 (centralLogClosedForm 1)) := by
    have hc : ContinuousAt centralLogClosedForm 1 := by
      unfold centralLogClosedForm
      fun_prop (disch := norm_num)
    exact hc.tendsto.mono_left inf_le_left
  exact tendsto_nhds_unique (hgen.congr' hopen) hclosed
end SquareMaximality.ClosedWalk
