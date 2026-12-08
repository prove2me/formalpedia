-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.avram_jump_measure_sigma_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:25:11.089088+00:00
-- url     : https://prove2.me/submissions/c60b331f-3c32-42c3-ba1f-ab1cda77cd48

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) : SigmaFinite X.ν := by
  let f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (min 1 (y^2))
  have hf : Measurable f := (measurable_const.min (measurable_id.pow_const (2 : ℕ))).ennreal_ofReal
  let s (n : ℕ) : Set ℝ := {y | (((n+1 : ℕ) : ℝ≥0∞))⁻¹ ≤ f y}
  let C : Set (Set ℝ) := insert (Ici 0) (range s)
  apply Measure.sigmaFinite_of_countable (S := C) ((countable_range s).insert (Ici 0))
  · intro y hy
    rcases (show y = Ici 0 ∨ y ∈ range s from mem_insert_iff.mp hy) with rfl | ⟨n,rfl⟩
    · rw [X.ν_Ici]; exact ENNReal.zero_lt_top
    · have hp := (mul_meas_ge_le_lintegral (μ := X.ν) hf (((n+1 : ℕ) : ℝ≥0∞))⁻¹).trans_lt X.ν_integrable
      have hn : (((n+1 : ℕ) : ℝ≥0∞))⁻¹ ≠ 0 := by simp
      by_contra! h
      rw [top_le_iff.mp h, ENNReal.mul_top hn] at hp
      exact (lt_irrefl _ hp)
  · apply eq_univ_of_forall
    intro y
    by_cases h : 0 ≤ y
    · exact mem_sUnion_of_mem h (mem_insert _ _)
    · have hp : Real.toNNReal (min 1 (y^2)) ≠ 0 := by
        have hsq : 0 < y^2 := sq_pos_of_ne_zero (ne_of_lt (lt_of_not_ge h))
        exact ne_of_gt (Real.toNNReal_pos.mpr (lt_min zero_lt_one hsq))
      have hpos : f y ≠ 0 := by simpa [f,ENNReal.ofReal] using hp
      obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hpos
      have hn' : (((n+1 : ℕ) : ℝ≥0∞))⁻¹ ≤ f y :=
        (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le
      exact mem_sUnion_of_mem (show y ∈ s n from hn') (mem_insert_of_mem _ (mem_range_self n))
