-- Prove2me | solution 1 for BareFunction.tendsto_eLpNorm_pi_component
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:33:25.131149+00:00
-- url     : https://prove2.me/submissions/7d917bf5-6b4d-4fcd-b1ad-af4a737752a5

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Theorems.hex_6d.hex_dd.Thm_BareFunction_eLpNorm_pi_component_le

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
set_option maxHeartbeats 800000
namespace BareFunction
theorem _root_.solution
    {p : ℝ≥0∞}
    {G : ℕ → α → (Fin d → ℝ)} {Gext : α → (Fin d → ℝ)}
    (hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0))
    (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ) atTop (nhds 0) := by
  -- Key: (fun x => G n x i - Gext x i) = (fun x => (G n x - Gext x) i)
  -- This is definitionally true for Fin d → ℝ (Pi subtraction), but we make it
  -- explicit to avoid expensive defeq checks inside tendsto_of_tendsto.
  have hle : ∀ n, eLpNorm (fun x => G n x i - Gext x i) p μ ≤
      eLpNorm (fun x => G n x - Gext x) p μ := by
    intro n
    -- Rewrite LHS to match eLpNorm_pi_component_le's input
    show eLpNorm (fun x => (G n - Gext) x i) p μ ≤ _
    exact eLpNorm_pi_component_le i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_tendsto
    (fun _ => bot_le) hle
end BareFunction
