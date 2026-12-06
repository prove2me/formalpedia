-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T23:13:12.832483+00:00
-- url     : https://prove2.me/submissions/b52ee9ef-eac2-47ed-ba49-ec1bc38ffa71

import Mathlib
import Theorems.hex_46.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights
import Theorems.hex_7c.hex_5f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
import Theorems.hex_3b.hex_64.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster
import Theorems.hex_4e.hex_6b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- Hausdorff difference sums `((−Δ)^j a)(k)` (local copy, as in B2-W2's file). -/
noncomputable def hausD (a : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)

/-- Hausdorff weights `w n k = C(n,k) ((−Δ)^{n−k} a)(k)`. -/
noncomputable def hausW (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * hausD a (n - k) k

/-- The Hausdorff approximant measures of B2-W2. -/
noncomputable def hausMu (a : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (n + 1), (hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)

theorem solution :
    ∀ a : ℕ → ℝ,
      (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
      ∃ γ : Measure ℝ, γ (Set.Icc 0 1)ᶜ = 0 ∧
        ∀ k : ℕ, a k = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ := by
  intro a ha
  obtain ⟨hsupp, hmass, hmom⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto a ha
  -- B2-W2's clauses, transported to the hausMu form by definitional unfolding.
  have hsupp' : ∀ n : ℕ, hausMu a n (Set.Icc 0 1)ᶜ = 0 := hsupp
  have hmass' : ∀ n : ℕ, hausMu a n Set.univ = (a 0).toNNReal := hmass
  have hmom' : ∀ j : ℕ, Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(hausMu a n))
      atTop (𝓝 (a j)) := hmom
  have hfin : ∀ n : ℕ, IsFiniteMeasure (hausMu a n) := fun n =>
    ⟨by rw [hmass' n]; exact ENNReal.coe_lt_top⟩
  -- Package the approximants as finite measures and extract a cluster point (B2-X).
  set μwF : ℕ → FiniteMeasure ℝ := fun n => ⟨hausMu a n, hfin n⟩ with hμwF
  have hcoe : ∀ n : ℕ, (μwF n : Measure ℝ) = hausMu a n := fun n => rfl
  have hsuppF : ∀ n : ℕ, (μwF n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := fun n => by
    rw [hcoe n]; exact hsupp' n
  obtain ⟨γF, hγsupp, hγcl⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster
      μwF (a 0).toNNReal hsuppF
      (fun n => le_of_eq (by rw [hcoe n]; exact hmass' n))
  -- Pass the moments through the cluster point (B2-M).
  refine ⟨(γF : Measure ℝ), hγsupp, fun k => ?_⟩
  exact (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage
    μwF γF a hγcl hsuppF hγsupp
    (fun j => by simpa only [hcoe] using hmom' j) k).symm
