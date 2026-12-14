-- Prove2me | solution 1 for EffHorizonProphet.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:02.688569+00:00
-- url     : https://prove2.me/submissions/f16e6c3f-2372-4be3-88dd-fbaf026831bf

import Mathlib
import Definitions.hex_22.hex_8b.Def_EffHorizonProphet_truncGeomMoment

open EffHorizonProphet Finset

private lemma geomMomentBounds (S : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let Z := ∑ j ∈ range S, r ^ j
    let A := ∑ j ∈ range S, (j : ℝ) * r ^ j
    let B := ∑ j ∈ range S, (j : ℝ) ^ 2 * r ^ j
    (1 - r) * A = r * Z - S * r ^ S ∧
    (1 - r) * (B - A) = 2 * r * A - S * ((S : ℝ) - 1) * r ^ S ∧
    2 * A ≤ ((S : ℝ) - 1) * Z := by
  induction S with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [sum_range_succ, Nat.cast_succ, pow_succ r n]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ih.1
    · linear_combination ih.2.1
    · have hs : (n : ℝ) * r ^ n ≤ ∑ j ∈ range n, r ^ j := by
        calc
          _ = ∑ _j ∈ range n, r ^ n := by simp
          _ ≤ _ := sum_le_sum fun j hj =>
            pow_le_pow_of_le_one hr0 hr1.le (mem_range.mp hj).le
      linear_combination ih.2.2 + hs

theorem solution (S : ℕ) (hS : 1 ≤ S) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    -truncGeomMoment S r 1 ≤ 2 * truncGeomMoment S r 1 ^ 2 - truncGeomMoment S r 2 ∧
      truncGeomMoment S r 2 ≤ 2 * truncGeomMoment S r 1 ^ 2 + truncGeomMoment S r 1 := by
  let Z := ∑ j ∈ range S, r ^ j
  let A := ∑ j ∈ range S, (j : ℝ) * r ^ j
  let B := ∑ j ∈ range S, (j : ℝ) ^ 2 * r ^ j
  have hZ : 0 < Z := by
    exact sum_pos' (fun j _ => pow_nonneg hr0 j) ⟨0, mem_range.mpr hS, by simp⟩
  obtain ⟨hA, hB, hC⟩ := geomMomentBounds S r hr0 hr1
  have hprod : 0 ≤ (1 - r) * (2 * A ^ 2 - Z * (B - A)) := by
    calc
      _ ≤ (S : ℝ) * r ^ S * (((S : ℝ) - 1) * Z - 2 * A) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hC)
      _ = _ := by linear_combination Z * hB - 2 * A * hA
  have hraw : Z * (B - A) ≤ 2 * A ^ 2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hr1))
  have h : truncGeomMoment S r 2 ≤ 2 * truncGeomMoment S r 1 ^ 2 + truncGeomMoment S r 1 := by
    simp only [truncGeomMoment, pow_one]
    change B / Z ≤ 2 * (A / Z) ^ 2 + A / Z
    field_simp
    linarith only [hraw]
  exact ⟨by linarith only [h], h⟩
