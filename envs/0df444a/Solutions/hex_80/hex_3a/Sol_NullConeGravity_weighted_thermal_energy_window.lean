-- Prove2me | solution 1 for NullConeGravity.weighted_thermal_energy_window
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:00:25.158313+00:00
-- url     : https://prove2.me/submissions/f95a0b16-1820-4c7d-ae80-946dfdd236f9

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

theorem solution {ι : Type*} (energy : ι → ℝ) (multiplicity : ι → ℕ)
    (positiveMultiplicity : ∀ i, 1 ≤ multiplicity i)
    (β R Z : ℝ) (positiveTemperature : 0 < β)
    (traceBound : ∀ S : Finset ι,
      (∑ i ∈ S, (multiplicity i : ℝ) * Real.exp (-(β * energy i))) ≤ Z) :
    ∃ S : Finset ι,
      (∀ i, i ∈ S ↔ energy i ≤ R) ∧
      (∑ i ∈ S, (multiplicity i : ℝ)) ≤ Real.exp (β * R) * Z := by
  classical
  have weightBound (S : Finset ι) (inBand : ∀ i ∈ S, energy i ≤ R) :
      (∑ i ∈ S, (multiplicity i : ℝ)) ≤ Real.exp (β * R) * Z := by
    have bound : Real.exp (-(β * R)) * (∑ i ∈ S, (multiplicity i : ℝ)) ≤ Z := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) (traceBound S)
      rw [mul_comm (Real.exp (-(β * R)))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (inBand i hi)
          positiveTemperature.le))) (Nat.cast_nonneg _)
    calc
      (∑ i ∈ S, (multiplicity i : ℝ)) =
          Real.exp (β * R) * (Real.exp (-(β * R)) * ∑ i ∈ S, (multiplicity i : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (β * R) * Z := mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
  have cardinalBound (S : Finset ι) (inBand : ∀ i ∈ S, energy i ≤ R) :
      (S.card : ℝ) ≤ Real.exp (β * R) * Z := by
    calc
      (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, (multiplicity i : ℝ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast positiveMultiplicity i
      _ ≤ _ := weightBound S inBand
  let band : Set ι := {i | energy i ≤ R}
  haveI : Finite band := by
    by_contra h
    haveI : Infinite band := not_finite_iff_infinite.mp h
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (β * R) * Z)
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq band n
    let e : band ↪ ι := Function.Embedding.subtype band
    have hInside : ∀ i ∈ S.map e, energy i ≤ R := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    have hcard := cardinalBound (S.map e) hInside
    rw [Finset.card_map, hS] at hcard
    exact (not_le_of_gt hn) hcard
  let hBand := Set.toFinite band
  refine ⟨hBand.toFinset, fun i => ?_, weightBound hBand.toFinset ?_⟩
  · exact hBand.mem_toFinset
  · intro i hi
    exact hBand.mem_toFinset.mp hi
