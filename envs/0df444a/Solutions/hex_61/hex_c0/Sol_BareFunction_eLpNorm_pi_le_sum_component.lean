-- Prove2me | solution 1 for BareFunction.eLpNorm_pi_le_sum_component
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:32:58.863918+00:00
-- url     : https://prove2.me/submissions/c38c2fe9-f853-441d-b67b-1a45d47edfc1

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace BareFunction
section General
variable {E : Type*} [NormedAddCommGroup E]
end General
section PiComponent
variable {d : ℕ}
private theorem pi_norm_le_sum_norms (f : Fin d → ℝ) :
    ‖f‖ ≤ ∑ i : Fin d, ‖f i‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).mpr ?_
  exact fun j => Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
end PiComponent
end BareFunction
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}
set_option maxHeartbeats 3200000
namespace BareFunction
theorem _root_.solution
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : α → (Fin d → ℝ)}
    (hF_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm F p μ ≤ ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
  calc eLpNorm F p μ
      ≤ eLpNorm (fun x => ∑ i : Fin d, ‖F x i‖) p μ :=
        eLpNorm_mono_real fun x => pi_norm_le_sum_norms (F x)
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖F x i‖) p μ := by
        let g : Fin d → α → ℝ := fun i x => ‖F x i‖
        have hg_aesm : ∀ i : Fin d, AEStronglyMeasurable (g i) μ :=
          fun i => (hF_comp_aesm i).norm
        suffices h : ∀ (s : Finset (Fin d)),
            eLpNorm (∑ i ∈ s, g i) p μ ≤ ∑ i ∈ s, eLpNorm (g i) p μ by
          have hg_eq : (fun x => ∑ i : Fin d, ‖F x i‖) = ∑ i : Fin d, g i := by
            ext x; simp [g, Finset.sum_apply]
          rw [hg_eq]; simp only [g]; exact h Finset.univ
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [eLpNorm_zero]
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          calc eLpNorm (g a + ∑ i ∈ s, g i) p μ
              ≤ eLpNorm (g a) p μ + eLpNorm (∑ i ∈ s, g i) p μ :=
                eLpNorm_add_le (hg_aesm a)
                  (Finset.aestronglyMeasurable_sum s fun i _ => hg_aesm i) hp1
            _ ≤ eLpNorm (g a) p μ + ∑ i ∈ s, eLpNorm (g i) p μ := by gcongr
    _ = ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by
        congr 1; ext i; exact eLpNorm_norm _
end BareFunction
