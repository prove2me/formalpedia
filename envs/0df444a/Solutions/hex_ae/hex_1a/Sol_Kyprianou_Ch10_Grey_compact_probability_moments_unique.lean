-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_probability_moments_unique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:47:59.589861+00:00
-- url     : https://prove2.me/submissions/ec8956f6-8049-4f0c-bc98-3dd339ab03c2

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

theorem solution {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    (g : C(X,ℝ)) (hg : Function.Injective g) (P Q : ProbabilityMeasure X)
    (h : ∀ n : ℕ, (∫ x, g x ^ n ∂(P : Measure X)) = ∫ x, g x ^ n ∂(Q : Measure X)) :
    P = Q := by
  let A := Algebra.adjoin ℝ ({g} : Set C(X,ℝ))
  have hSep : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨g,⟨g,Algebra.self_mem_adjoin_singleton ℝ g,rfl⟩,fun H => hxy (hg H)⟩
  let L (μ : ProbabilityMeasure X) : C(X,ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ x, f x ∂(μ : Measure X)
        map_add' := by
          intro f h
          exact integral_add ((BoundedContinuousFunction.mkOfCompact f).integrable _)
            ((BoundedContinuousFunction.mkOfCompact h).integrable _)
        map_smul' := by
          intro r f
          exact integral_const_mul r _ } 1 (by
      intro f
      simpa using (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm (μ : Measure X))
  have hs : Set.EqOn (L P) (L Q) (Submonoid.powers g : Set C(X,ℝ)) := by
    intro f hf
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff f g).mp hf
    exact h n
  have H := ContinuousLinearMap.eqOn_closure_span (R₁ := ℝ) hs
  have hh : closure (Submodule.span ℝ (Submonoid.powers g : Set C(X, ℝ)) : Set C(X,ℝ)) = univ := by
    have hp : (Submodule.span ℝ (Submonoid.powers g : Set C(X, ℝ)) : Set C(X,ℝ)) = A := by
      rw [Submonoid.powers_eq_closure,← Algebra.adjoin_eq_span]
      rfl
    rw [hp,← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hSep]
    rfl
  rw [hh] at H
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact H (show f.toContinuousMap ∈ univ from mem_univ _)
