-- Prove2me | solution 1 for Kakeya.finite_kakeya_bound_div
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:05:27.191213+00:00
-- url     : https://prove2.me/submissions/7b35def1-92b8-44c0-928c-5a415f80bbaa

/-
Kakeya/FiniteKakeya.lean

Layer B: the finite / discretised Kakeya estimate.

The engine is `Kakeya.second_moment`.  Applying it to a family of `N` thin tubes of
area `c` whose total pairwise overlap is at most `M` gives

  |⋃ᵢ Tᵢ| ≥ (N · c)² / M,

which for the geometric input of `Kakeya.Tubes` (`N ≈ 1/δ` directions, `c = 2δ`,
`M ≲ log (1/δ)`) yields Córdoba's bound `|⋃ᵢ Tᵢ| ≳ 1 / log (1/δ)`.
-/
import Mathlib
import Theorems.hex_2b.hex_ad.Thm_Kakeya_finite_kakeya_bound

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Finset

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Finset

open Kakeya



theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*}
    [Fintype ι] (T : ι → Set α) (hT : ∀ i, MeasurableSet (T i)) (Nc M : ℝ≥0∞)
    (h1 : Nc ≤ ∑ i, μ (T i)) (h2 : (∑ i, ∑ j, μ (T i ∩ T j)) ≤ M)
    (hM : M ≠ 0) (hMtop : M ≠ ⊤) :
    Nc ^ 2 / M ≤ μ (⋃ i, T i) := by
  rw [ENNReal.div_le_iff_le_mul (Or.inl hM) (Or.inl hMtop)]
  simpa [mul_comm] using finite_kakeya_bound μ T hT Nc M h1 h2
