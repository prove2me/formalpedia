-- Prove2me | solution 1 for RicciSolitons4D.constant_potential_einstein
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:01:34.035368+00:00
-- url     : https://prove2.me/submissions/a0e8b539-199f-40ad-ae47-9bf5caa3f734

import Mathlib
import Definitions.hex_a3.hex_29.Def_RicciSolitons4D_Defs
open RicciSolitons4D

open Bundle
open scoped Bundle ContDiff Manifold

theorem solution
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
      [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (f : M → ℝ) (lam : ℝ) (h : IsGradientShrinkingRicciSoliton M f lam)
    (hf : ∃ c, ∀ x, f x = c) : IsEinstein M := by
  have hF : ∀ (c : ℝ) (p : M), funInChart M (fun _ => c) p = fun _ => c := fun c p => funext fun _ => rfl
  have hP : ∀ (c : ℝ) (i : Fin 4), partialDeriv (fun _ : Model4 => c) i = fun _ => 0 := by
    intro c i; funext y; simp [partialDeriv]
  obtain ⟨c, hc⟩ := hf
  have hfc : f = fun _ => c := funext hc
  subst hfc
  obtain ⟨-, -, hs⟩ := h
  refine ⟨lam, fun p j k => ?_⟩
  have := hs p j k
  simp only [hessianInChart, hF, hP] at this ⊢
  rw [← this]
  simp [partialDeriv]


