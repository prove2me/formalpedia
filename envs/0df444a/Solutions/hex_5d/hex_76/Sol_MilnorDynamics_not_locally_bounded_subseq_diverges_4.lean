-- Prove2me | solution 4 for MilnorDynamics.not_locally_bounded_subseq_diverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-02T01:11:59.001423+00:00
-- url     : https://prove2.me/submissions/8d7adab7-b1b4-4077-ac41-4696c4aa578d

import Mathlib
import Definitions.hex_12.hex_69.Def_MilnorDynamics_NormalFamilies
import Theorems.hex_21.hex_77.Thm_MilnorDynamics_exists_subseq_escapes_locally
import Theorems.hex_3e.hex_24.Thm_MilnorDynamics_escapes_on_compacts_implies_diverges

open scoped OnePoint
open Filter Set
open MilnorDynamics

/-- **Montel's escape step, reduced to the escape child and the proved metric bridge.**

`exists_subseq_escapes_locally` gives the subsequence that escapes on every compact of `U`,
and the Proved `escapes_on_compacts_implies_diverges` turns that uniform escape into
`DivergesLocallyUniformlyFrom`.  Neither step adds analytic content of its own. -/
theorem solution (U : Set ℂ) (hU : IsOpen U)
    (hUc : IsConnected U)
    (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U ∧ MapsTo (f n) U ({0, 1}ᶜ : Set ℂ))
    (hbdd : ∃ K ⊆ U, IsCompact K ∧
      ¬ (∃ M : ℝ, ∀ n, ∀ z ∈ K, ‖f n z‖ ≤ M)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      DivergesLocallyUniformlyFrom (fun n => f (φ n)) U ({0, 1}ᶜ : Set ℂ) := by
  obtain ⟨φ, hφ, hesc⟩ := exists_subseq_escapes_locally U hU hUc f hf hbdd
  refine ⟨φ, hφ, ?_⟩
  exact escapes_on_compacts_implies_diverges U hU (fun n => f (φ n)) (fun n => hf (φ n)) hesc
