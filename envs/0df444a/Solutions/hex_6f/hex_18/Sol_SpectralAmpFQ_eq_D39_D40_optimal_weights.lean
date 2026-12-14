-- Prove2me | solution 1 for SpectralAmpFQ.eq_D39_D40_optimal_weights
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:49.890431+00:00
-- url     : https://prove2.me/submissions/f53b8d6d-5fca-4a0c-840b-0dcb54bf9668

import Mathlib
import Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD

set_option autoImplicit false

open scoped Matrix ComplexOrder
open SpectralAmpFQ

noncomputable section

theorem solution (L : ℕ) (hL : 1 ≤ L) (ζ : Fin L → ℝ) (hζ : ∀ ℓ, 0 < ζ ℓ) :
    (∀ wt : Fin L → ℝ, (∀ ℓ, 0 < wt ℓ) → ∑ ℓ, wt ℓ = 1 →
      (∑ ℓ, ζ ℓ) ^ 2 ≤ ∑ ℓ, ζ ℓ ^ 2 / wt ℓ ∧
      (∑ ℓ, ζ ℓ ^ 2 / wt ℓ = (∑ ℓ, ζ ℓ) ^ 2 → wt = fun ℓ => ζ ℓ / ∑ m, ζ m)) ∧
    (∀ ℓ, 0 < ζ ℓ / ∑ m, ζ m) ∧ (∑ ℓ, ζ ℓ / ∑ m, ζ m) = 1 ∧
    ∑ ℓ, ζ ℓ ^ 2 / (ζ ℓ / ∑ m, ζ m) = (∑ ℓ, ζ ℓ) ^ 2 ∧
    ∀ n : ℕ, Odd n → ∀ Ω : ℝ, 0 < Ω →
      beta1 n Ω ζ (fun ℓ => ζ ℓ / ∑ m, ζ m) =
        ((gridG0 n).card : ℝ) * (32 * Real.pi ^ 2 * (∑ ℓ, ζ ℓ) ^ 2 / Ω ^ 2) *
          ∑ ν ∈ gridG0 n, 1 / kSq Ω ν ^ 3 := by
  let Z := ∑ ℓ, ζ ℓ
  have hZ : 0 < Z :=
    Finset.sum_pos (fun ℓ _ => hζ ℓ) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hopt : ∑ ℓ, ζ ℓ ^ 2 / (ζ ℓ / Z) = Z ^ 2 := by
    calc
      _ = ∑ ℓ, ζ ℓ * Z := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        field_simp [(hζ ℓ).ne', hZ.ne'] <;> ring
      _ = Z ^ 2 := by rw [← Finset.sum_mul, sq]
  refine ⟨?_, fun ℓ => div_pos (hζ ℓ) hZ, ?_, hopt, ?_⟩
  · intro wt hwt hsum
    have hgap : ∑ ℓ, (ζ ℓ - Z * wt ℓ) ^ 2 / wt ℓ = (∑ ℓ, ζ ℓ ^ 2 / wt ℓ) - Z ^ 2 := by
      calc
        _ = ∑ ℓ, (ζ ℓ ^ 2 / wt ℓ - 2 * Z * ζ ℓ + Z ^ 2 * wt ℓ) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          field_simp [(hwt ℓ).ne']
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hsum]
          dsimp [Z]
          ring
    have hnn : ∀ ℓ ∈ Finset.univ, 0 ≤ (ζ ℓ - Z * wt ℓ) ^ 2 / wt ℓ :=
      fun ℓ _ => div_nonneg (sq_nonneg _) (hwt ℓ).le
    constructor
    · exact sub_nonneg.mp (hgap ▸ Finset.sum_nonneg hnn)
    · intro heq
      have hz : ∑ ℓ, (ζ ℓ - Z * wt ℓ) ^ 2 / wt ℓ = 0 := by
        rw [hgap, heq]
        exact sub_self _
      funext ℓ
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz ℓ (Finset.mem_univ _)
      have hs := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (hwt ℓ).ne')
      exact (eq_div_iff hZ.ne').mpr ((mul_comm _ _).trans (sub_eq_zero.mp hs).symm)
  · rw [← Finset.sum_div, div_self hZ.ne']
  · intro n _ Ω _
    unfold beta1
    rw [hopt]
    dsimp [Z]
    ring
