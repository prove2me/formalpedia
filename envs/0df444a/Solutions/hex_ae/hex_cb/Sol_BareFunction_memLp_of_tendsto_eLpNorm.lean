-- Prove2me | solution 1 for BareFunction.memLp_of_tendsto_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:32:58.36403+00:00
-- url     : https://prove2.me/submissions/0a2d0ff8-dc27-4951-97a0-d801e159039f

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {E : Type*} [NormedAddCommGroup E]
namespace BareFunction
theorem _root_.solution
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g : α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hg_aesm : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0)) :
    MemLp g p μ := by
  refine ⟨hg_aesm, ?_⟩
  -- Find N with eLpNorm (f N - g) < 1
  obtain ⟨N, hN⟩ := (hfg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  -- g = f N - (f N - g), so eLpNorm g ≤ eLpNorm (f N) + eLpNorm (f N - g)
  calc eLpNorm g p μ
      = eLpNorm (f N - (f N - g)) p μ := by congr 1; ext x; simp
    _ ≤ eLpNorm (f N) p μ + eLpNorm (f N - g) p μ :=
        eLpNorm_sub_le (hf_memLp N).aestronglyMeasurable
          ((hf_memLp N).aestronglyMeasurable.sub hg_aesm) hp
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨(hf_memLp N).eLpNorm_lt_top, lt_of_lt_of_le hN (by norm_num)⟩
end BareFunction
