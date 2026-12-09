-- Prove2me | solution 1 for Noba2021.Bridges.variationBoundFromMonotonePair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:34:21.822418+00:00
-- url     : https://prove2.me/submissions/3928588d-4d0f-460a-a2cf-3eda36b9874f

import Mathlib
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution (Y A B : ℝ → ℝ) (s t : ℝ)
    (hA : MonotoneOn A (Icc s t)) (hB : MonotoneOn B (Icc s t))
    (hY : ∀ u ∈ Icc s t, Y u = A u - B u) :
    eVariationOn Y (Icc s t) ≤ ENNReal.ofReal (A t - A s + (B t - B s)) := by
  apply iSup_le
  rintro ⟨n, ⟨u,hu,hus⟩⟩
  let k := fun i : ℕ => A (u (i+1)) - A (u i) + (B (u (i+1)) - B (u i))
  have hk (i : ℕ) : 0 ≤ k i :=
    add_nonneg (sub_nonneg.mpr (hA (hus i) (hus (i+1)) (hu (Nat.le_succ i))))
      (sub_nonneg.mpr (hB (hus i) (hus (i+1)) (hu (Nat.le_succ i))))
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (k i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [edist_dist,Real.dist_eq, hY _ (hus (i+1)), hY _ (hus i)]
      apply ENNReal.ofReal_le_ofReal
      have ha := hA (hus i) (hus (i+1)) (hu (Nat.le_succ i))
      have hb := hB (hus i) (hus (i+1)) (hu (Nat.le_succ i))
      apply abs_le.mpr
      dsimp [k]
      constructor <;> linarith
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, k i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hk i)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [k,Finset.sum_add_distrib]
      rw [Finset.sum_range_sub (fun j => A (u j)),Finset.sum_range_sub (fun j => B (u j))]
      have hst : s ≤ t := (hus 0).1.trans (hus 0).2
      have hs : s ∈ Icc s t := ⟨le_rfl,hst⟩
      have ht : t ∈ Icc s t := ⟨hst,le_rfl⟩
      linarith [hA hs (hus 0) (hus 0).1, hA (hus n) ht (hus n).2,
        hB hs (hus 0) (hus 0).1, hB (hus n) ht (hus n).2]
