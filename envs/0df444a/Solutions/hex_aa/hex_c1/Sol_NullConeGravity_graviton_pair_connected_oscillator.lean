-- Prove2me | solution 1 for NullConeGravity.graviton_pair_connected_oscillator
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:52:32.511016+00:00
-- url     : https://prove2.me/submissions/3f193529-6b84-48ec-af31-9cc4572d9d4a

import Definitions.hex_59.hex_b8.Def_NullConeRadial_entry
import Theorems.hex_c1.hex_b9.Thm_NullConeGravity_graviton_pair_closed_form
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter NullConeGravity
open scoped Topology

noncomputable section

namespace NullConeOscillator
open MvPolynomial
variable {ι : Type*}

private theorem vacuum_rotate (phase : ι → ℂ) (p : State ι) :
    vacuumValue (rotate phase p) = vacuumValue p := by
  simp [vacuumValue, rotate, aeval_bind₁]

private theorem square_expansion (t : ℂ) (i : ι) (p : State ι) :
    square t i p = C (t ^ 2) *
      (X i ^ 2 * p + p + 2 * X i * pderiv i p + pderiv i (pderiv i p)) := by
  simp only [square, coordinate, map_add, pderiv_mul, pderiv_C, pderiv_X_self, map_pow, zero_mul, zero_add]
  ring

private theorem centered_pair (t : ℂ) (i : ι) :
    square t i 1 - C (t ^ 2) = C (t ^ 2) * X i ^ 2 := by
  rw [square_expansion]
  simp only [pderiv_one, map_zero, mul_one, mul_zero, add_zero]
  ring

private theorem vacuum_square (t : ℂ) (i : ι) (p : State ι) :
    vacuumValue (square t i p) =
      t ^ 2 * (vacuumValue p + vacuumValue (pderiv i (pderiv i p))) := by
  simp [square_expansion, vacuumValue]

private theorem second_pair (i j : ι) [DecidableEq ι] :
    pderiv i (pderiv i ((X j : State ι) ^ 2)) = if i = j then 2 else 0 := by
  by_cases h : i = j
  · subst j; simp [pow_two, ← one_add_one_eq_two]
  · simp [pow_two, h, Ne.symm h]

private theorem connected_entry [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
    connected width phase i j = if i = j then 2 * width j ^ 4 * phase j ^ 2 else 0 := by
  have rotated : rotate phase (square (width j) j 1) =
      C ((width j) ^ 2 * phase j ^ 2) * X j ^ 2 + C ((width j) ^ 2) := by
    rw [eq_add_of_sub_eq (centered_pair (width j) j)]
    simp [rotate, mul_pow]
    ring
  simp only [connected, vacuum_rotate, rotated, vacuum_square, pderiv_one, map_zero, map_add,
    pderiv_C_mul, pderiv_C, add_zero, second_pair]
  by_cases h : i = j
  · subst j; simp [vacuumValue, ← one_add_one_eq_two]; ring
  · simp [h, vacuumValue]

end NullConeOscillator

namespace NullConeRadial
open NullConeOscillator

private theorem width_sq {s : ℝ} (hs : 0 < s) (k : ℕ) : width s k ^ 2 = (radialVar s k : ℂ) := by
  have h : 0 ≤ radialVar s k := by unfold radialVar; positivity
  unfold width
  exact_mod_cast Real.sq_sqrt h

private theorem phase_sq (s : ℝ) (k : ℕ) :
    phase s k ^ 2 = Complex.exp (-2 * Complex.I * (k + 1 : ℂ) / (s : ℂ)) := by
  rw [phase, pow_two, ← Complex.exp_add]
  congr 1
  ring

private theorem entry_eq {s : ℝ} (hs : 0 < s) {N : ℕ} (i j : Fin N) :
    entry s i j = if i = j then pairTerm s j else 0 := by
  rw [entry, connected_entry]
  split_ifs
  · rw [show width s (j : ℕ) ^ 4 = (width s j ^ 2) ^ 2 by ring,
      width_sq hs, phase_sq, pairTerm]
  · rfl

/-- The left side is the connected, rotated vacuum correlation of the two quadratic
sources with all N radial modes. Physical mode number is the zero-based index plus one. -/
private theorem finite_connected_overlap {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, entry s i j) = ∑ k ∈ Finset.range N, pairTerm s k := by
  simp only [entry_eq hs]
  simp [Fin.sum_univ_eq_sum_range]

end NullConeRadial

theorem solution {s : ℝ} (hs : 0 < s) :
    (∀ (N : ℕ) (i j : Fin N), NullConeRadial.entry s i j = if i = j then pairTerm s j else 0) ∧
    (∀ N : ℕ, (∑ i : Fin N, ∑ j : Fin N, NullConeRadial.entry s i j) =
      ∑ k ∈ Finset.range N, pairTerm s k) ∧
    Tendsto (fun N => ∑ i : Fin N, ∑ j : Fin N, NullConeRadial.entry s i j) atTop
      (𝓝 (dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by
  refine ⟨fun _ i j => NullConeRadial.entry_eq hs i j,
    NullConeRadial.finite_connected_overlap hs, ?_⟩
  obtain ⟨absSum, value⟩ := graviton_pair_closed_form s hs
  simp only [NullConeRadial.finite_connected_overlap hs]
  rw [← value]
  exact absSum.of_norm.hasSum.tendsto_sum_nat

end
