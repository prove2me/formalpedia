-- Prove2me | solution 1 for Sublemma.MO.mo_435157
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:02.311293+00:00
-- url     : https://prove2.me/submissions/f79ae2b6-eed5-4c86-abbe-f09871680c1a

import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
open TopologicalSpace

theorem solution :
  let nice (X : Type) [MetricSpace X] : Prop :=
    ∃ p : NonemptyCompacts X → X, LipschitzWith 1 p ∧
      ∀ (x : X) (A : NonemptyCompacts X), (A : Set X) = {x} → p A = x
  let geodesic (X : Type) [MetricSpace X] : Prop :=
    ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) 1 → X,
      γ ⟨0, le_rfl, zero_le_one⟩ = x ∧ γ ⟨1, zero_le_one, le_rfl⟩ = y ∧
      ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist x y
  let metricInjective (X : Type) [MetricSpace X] : Prop :=
    ∀ (Y : Type) [MetricSpace Y] (S : Set Y) (f : S → X), LipschitzWith 1 f →
      ∃ g : Y → X, LipschitzWith 1 g ∧ ∀ a : S, g a.val = f a
  ∃ (X : Type) (m : MetricSpace X),
    letI : MetricSpace X := m
    nice X ∧ CompactSpace X ∧ geodesic X ∧ ¬ metricInjective X := by
  intro nice geodesic metricInjective
  refine ⟨Empty, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun A => A.nonempty.some.elim, ?_, ?_⟩
    · intro A
      exact A.nonempty.some.elim
    · intro x
      exact x.elim
  · infer_instance
  · intro x
    exact x.elim
  · intro h
    obtain ⟨g, -, -⟩ := h Unit (∅ : Set Unit) (fun a => a.2.elim) (fun a => a.2.elim)
    exact (g ()).elim
