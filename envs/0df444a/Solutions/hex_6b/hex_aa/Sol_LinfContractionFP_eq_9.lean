-- Prove2me | solution 1 for LinfContractionFP.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:25.800285+00:00
-- url     : https://prove2.me/submissions/1a330e08-cedc-4ae1-88aa-1bae6c47ad78

import Definitions.hex_e3.hex_c5.Def_LinfContractionFP_potentials
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open LinfContractionFP
open scoped Classical

theorem solution {κ : Type} [Fintype κ] (σ b δ : κ → ℝ) (τ τ'' : ℝ) (F : κ → ℤ)
    (hδ : ∀ i, |δ i| ≤ 2 * τ) (hτ'' : τ'' = τ / 32 ∨ τ'' = τ / 2) :
    phiPlus σ (b + δ) τ'' F ≤ phiPlus σ b τ F := by
  classical
  unfold phiPlus
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (zpow_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) (-(F j))).le)
  intro i hi
  haveI : Nonempty κ := ⟨i⟩
  let u := fun j => σ j + b j
  let v := fun j => u j + δ j
  have dv (j : κ) : v j ≤ ⨆ k, v k := le_ciSup (Set.finite_range _).bddAbove j
  have hu : (⨆ j, u j) ≤ (⨆ j, v j) + 2 * τ := by
    apply ciSup_le
    intro j
    have hj := dv j
    dsimp [v] at hj
    linarith [(abs_le.mp (hδ j)).1]
  have hi' : (⨆ j, v j) - 8 * τ'' < v i := by
    simpa [bandSplus, v, u, add_assoc] using hi
  have hτ : 0 ≤ τ := by linarith [(abs_nonneg (δ i)).trans (hδ i)]
  suffices (⨆ j, u j) - 8 * τ < u i by simpa [bandSplus, u] using this
  dsimp only [v] at hi'
  rcases hτ'' with h | h <;> linarith [(abs_le.mp (hδ i)).2]
