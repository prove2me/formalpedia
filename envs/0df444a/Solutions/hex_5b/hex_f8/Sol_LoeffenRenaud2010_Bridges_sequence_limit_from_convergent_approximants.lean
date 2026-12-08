-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.sequence_limit_from_convergent_approximants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:19:42.910991+00:00
-- url     : https://prove2.me/submissions/dd3b3e8c-2b9b-4eaa-9c35-8090959ced0b

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℕ → ℝ)
    (hApprox : ∀ ε > 0, ∃ h : ℕ → ℝ, ∃ l : ℝ,
      Tendsto h atTop (𝓝 l) ∧ ∀ n, dist (g n) (h n) ≤ ε) :
    ∃ l : ℝ, Tendsto g atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨h,l,hLim,herr⟩ := hApprox (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.1 (hLim.cauchySeq) (ε/4) (by linarith))
  refine ⟨N,?_⟩
  intro i hi j hj
  have H := hN i hi j hj
  have hd := dist_triangle (g i) (h i) (g j)
  have he := dist_triangle (h i) (h j) (g j)
  have hlast : dist (h j) (g j) ≤ ε/4 := by rw [dist_comm]; exact herr j
  linarith [herr i]
