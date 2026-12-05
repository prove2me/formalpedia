-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.barrier_grid_lags_reference_level_by_one_step
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:40:28.250182+00:00
-- url     : https://prove2.me/submissions/42388f96-024e-4a1a-b3ef-254cdd22fb35

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set

private theorem grid_good (C : ℝ → Prop) (u d : ℝ) (hu : 0 ≤ u) (hd : 0 < d)
    (hU : ∀ v, C v → v ≤ u) :
    let A := {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * d ∧ (n = 0 ∨ C v)}
    A.Nonempty ∧ BddAbove A := by
  intro A
  refine ⟨⟨0, 0, by simp, Or.inl rfl⟩, u, ?_⟩
  rintro v ⟨n, rfl, h | h⟩
  · simpa [h] using hu
  · exact hU _ h

theorem solution (C : ℝ → Prop) (u d : ℝ) (hu : 0 ≤ u) (hd : 0 < d)
    (hL : ∀ v, 0 ≤ v → v < u → C v) (hU : ∀ v, C v → v ≤ u) :
    let S := fun e : ℝ => sSup {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * e ∧ (n = 0 ∨ C v)}
    0 ≤ S d ∧ S d ≤ u ∧ u - d ≤ S d ∧ ∀ k : ℕ, 0 < k → S ((k : ℝ) * d) ≤ S d := by
  intro S
  let A := {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * d ∧ (n = 0 ∨ C v)}
  have hS : S d = sSup A := rfl
  obtain ⟨hAn, hAb⟩ := grid_good C u d hu hd hU
  have h0 : 0 ≤ S d := by
    rw [hS]
    exact le_csSup hAb ⟨0, by simp, Or.inl rfl⟩
  have hdu : S d ≤ u := by
    rw [hS]
    refine csSup_le hAn ?_
    rintro v ⟨n, rfl, h | h⟩
    · simpa [h] using hu
    · exact hU _ h
  refine ⟨h0, hdu, ?_, ?_⟩
  · by_contra! h
    let n := ⌊S d / d⌋₊
    have hn1 : (n : ℝ) ≤ S d / d := Nat.floor_le (div_nonneg h0 hd.le)
    have hn2 : S d / d < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnl : S d < ((n + 1 : ℕ) : ℝ) * d := by
      rw [Nat.cast_add_one, ← div_lt_iff₀ hd]
      exact hn2
    have hnr : ((n + 1 : ℕ) : ℝ) * d < u := by
      rw [Nat.cast_add_one, add_mul, one_mul]
      have hh := (le_div_iff₀ hd).mp hn1
      linarith
    have hC := hL _ (mul_nonneg (Nat.cast_nonneg _) hd.le) hnr
    exact hnl.not_ge (le_csSup hAb ⟨n + 1, rfl, Or.inr hC⟩)
  · intro k hk
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    obtain ⟨hn, hb⟩ := grid_good C u ((k : ℝ) * d) hu (mul_pos hk' hd) hU
    refine csSup_le hn ?_
    rintro v ⟨n, rfl, h | h⟩
    · simpa [h] using h0
    · apply le_csSup hAb
      refine ⟨n * k, ?_, Or.inr h⟩
      rw [Nat.cast_mul, mul_assoc]
