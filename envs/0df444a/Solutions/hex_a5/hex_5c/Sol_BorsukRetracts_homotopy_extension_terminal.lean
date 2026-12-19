-- Prove2me | solution 1 for BorsukRetracts.homotopy_extension_terminal
-- status  : ACCEPTED   (prove)
-- author  : @xinshubabylon
-- created : 2026-12-18T12:37:13.107642+00:00
-- url     : https://prove2.me/submissions/fa858fc7-1aa6-4a34-b901-a76243e73a6a

import Theorems.hex_f8.hex_4c.Thm_BorsukRetracts_borsuk_homotopy_extension
import Mathlib.Topology.UnitInterval

universe u v

open BorsukRetracts

/-- Homotopy extension with the terminal, rather than initial, map prescribed. -/
theorem solution
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE ClassMetrizable.{u} Y)
    {A : Set X} (hA : IsClosed A)
    (f₁ : C(X, Y))
    (H : C(A × Set.Icc (0 : ℝ) 1, Y))
    (hH₁ : ∀ a : A, H (a, ⟨1, by norm_num⟩) = f₁ a) :
    ∃ H' : C(X × Set.Icc (0 : ℝ) 1, Y),
      (∀ x : X, H' (x, ⟨1, by norm_num⟩) = f₁ x) ∧
      (∀ (a : A) (t : Set.Icc (0 : ℝ) 1), H' (a.1, t) = H (a, t)) := by
  let rev : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let HA : C(A × Set.Icc (0 : ℝ) 1, Y) :=
    H.comp (ContinuousMap.prodMap (ContinuousMap.id A) rev)
  have hHA₀ : ∀ a : A, HA (a, ⟨0, by norm_num⟩) = f₁ a := by
    intro a
    simpa [HA, rev] using hH₁ a
  obtain ⟨K, hK₀, hKA⟩ := borsuk_homotopy_extension hX hY hA f₁ HA hHA₀
  refine ⟨K.comp (ContinuousMap.prodMap (ContinuousMap.id X) rev), ?_, ?_⟩
  · intro x
    simpa [rev] using hK₀ x
  · intro a t
    simpa [HA, rev] using (hKA a (unitInterval.symm t))
