-- Prove2me | solution 1 for GlobalTheory.PolExists.exists_sum_wedge
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:54:59.577229+00:00
-- url     : https://prove2.me/submissions/ef5ed165-460f-4e1c-9834-861e48699207

import Mathlib

noncomputable section
open NumberField
open AlgebraicGeometry CategoryTheory

theorem solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (w : ⋀[R]^2 M) :
    ∃ (n : ℕ) (a b : Fin n → M), ∑ k, exteriorPower.ιMulti R 2 ![a k, b k] = w := by
  have hsmul : ∀ (r : R) (x y : M),
      exteriorPower.ιMulti R 2 ![r • x, y] = r • exteriorPower.ιMulti R 2 ![x, y] := by
    intro r x y
    have := (exteriorPower.ιMulti R 2 (M := M)).map_update_smul ![x, y] 0 r x
    have e1 : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by
      ext i; fin_cases i <;> rfl
    have e2 : Function.update ![x, y] 0 x = ![x, y] := by
      ext i; fin_cases i <;> rfl
    rwa [e1, e2] at this
  have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2 (M := M))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    refine ⟨1, fun _ => m 0, fun _ => m 1, ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton]
    congr 1; ext i; fin_cases i <;> rfl
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, a₁, b₁, rfl⟩ := hx
    obtain ⟨n₂, a₂, b₂, rfl⟩ := hy
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    simp [Fin.sum_univ_add]
  | smul r x _ hx =>
    obtain ⟨n, a, b, rfl⟩ := hx
    refine ⟨n, fun k => r • a k, b, ?_⟩
    simp [hsmul, Finset.smul_sum]
