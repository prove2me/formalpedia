-- Prove2me | solution 1 for RankCutFacility.Shifted.later_rank_grid
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:18.811202+00:00
-- url     : https://prove2.me/submissions/33f5ed73-11c9-45fb-a5b8-2cf2fa0f8114

import Definitions.hex_73.hex_32.Def_RankCutFacility_Shifted_Analysis

/-!
# Lemma 4.4 — finite later-rank grid estimate

With `λ_j = penalty n j μ δ = min 1 ((j - 1 + δ) / (n μ))` the claim is

  `(∑_{j = T+1}^{n} (1 - λ_j) 1{λ_j ≤ x}) / (n - T) ≤ μ (x - λ_T)⁺`.

The proof compares the sum with a telescoping sum:

* `λ` is nondecreasing in the rank (`penalty_le_succ`) and bounded by `1` (`penalty_le_one`);
* every summand is paid for by an increment of `λ`:
  `1 - λ_{m+1} ≤ (n - T) μ (λ_{m+1} - λ_m)` for `m ≥ T` (`step`);
* an induction on the upper end `m` of the range then gives
  `S_m ≤ (n - T) μ (x - λ_T)⁺`, and `S_m ≤ (n - T) μ (λ_m - λ_T)` whenever `λ_m ≤ x`.
-/

noncomputable section
open scoped BigOperators

open RankCutFacility.Shifted

namespace LaterRankGridSol

/-- The penalty is nondecreasing in the rank. -/
theorem penalty_le_succ (n m : ℕ) (μ δ : ℝ) (hμ : 0 < μ) :
    penalty n m μ δ ≤ penalty n (m + 1) μ δ := by
  unfold penalty clock
  refine min_le_min le_rfl ?_
  refine div_le_div_of_nonneg_right ?_ hμ.le
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  push_cast
  linarith

/-- The penalty never exceeds `1`. -/
theorem penalty_le_one (n m : ℕ) (μ δ : ℝ) : penalty n m μ δ ≤ 1 := by
  unfold penalty
  exact min_le_left _ _

/-- One step of the grid: for `m ≥ T` the deficit `1 - λ_{m+1}` is at most the increment
`λ_{m+1} - λ_m` scaled by `(n - T) μ`. -/
theorem step (n T m : ℕ) (hTn : T < n) (hTm : T ≤ m)
    (μ δ : ℝ) (hμ : 0 < μ ∧ μ ≤ 1) (hδ : 0 < δ) :
    1 - penalty n (m + 1) μ δ ≤
      ((n : ℝ) - (T : ℝ)) * μ * (penalty n (m + 1) μ δ - penalty n m μ δ) := by
  have hn : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le T) hTn
    exact_mod_cast this
  have hTn' : (T : ℝ) < (n : ℝ) := by exact_mod_cast hTn
  have hTm' : (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hK : 0 ≤ ((n : ℝ) - (T : ℝ)) * μ := mul_nonneg (by linarith) hμ.1.le
  have hnμ : 0 < (n : ℝ) * μ := mul_pos hn hμ.1
  by_cases h1 : 1 ≤ clock n (m + 1) δ / μ
  · -- the later penalty is saturated: the left side vanishes
    have e1 : penalty n (m + 1) μ δ = 1 := by
      unfold penalty
      exact min_eq_left h1
    rw [e1, sub_self]
    exact mul_nonneg hK (sub_nonneg.mpr (penalty_le_one n m μ δ))
  · -- both penalties are unsaturated: the increment is exactly `1 / (n μ)`
    have h1' : clock n (m + 1) δ / μ < 1 := lt_of_not_ge h1
    have hc : clock n m δ / μ ≤ clock n (m + 1) δ / μ := by
      unfold clock
      refine div_le_div_of_nonneg_right ?_ hμ.1.le
      refine div_le_div_of_nonneg_right ?_ hn.le
      push_cast
      linarith
    have e1 : penalty n (m + 1) μ δ = clock n (m + 1) δ / μ := by
      unfold penalty
      exact min_eq_right h1'.le
    have e0 : penalty n m μ δ = clock n m δ / μ := by
      unfold penalty
      exact min_eq_right (hc.trans h1'.le)
    have c1 : clock n (m + 1) δ / μ = ((m : ℝ) + δ) / ((n : ℝ) * μ) := by
      unfold clock
      push_cast
      rw [div_div]
      congr 1
      ring
    have c0 : clock n m δ / μ = ((m : ℝ) - 1 + δ) / ((n : ℝ) * μ) := by
      unfold clock
      rw [div_div]
    rw [e1, e0, c1, c0]
    have d : ((m : ℝ) + δ) / ((n : ℝ) * μ) - ((m : ℝ) - 1 + δ) / ((n : ℝ) * μ)
        = 1 / ((n : ℝ) * μ) := by
      rw [← sub_div]
      congr 1
      ring
    rw [d]
    have l : 1 - ((m : ℝ) + δ) / ((n : ℝ) * μ)
        = ((n : ℝ) * μ - (m : ℝ) - δ) / ((n : ℝ) * μ) := by
      rw [eq_div_iff hnμ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hnμ.ne']
      ring
    rw [l, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hnμ.le
    -- what remains is `n μ - m - δ ≤ (n - T) μ`, i.e. `T μ ≤ m + δ`
    have hTμ : (T : ℝ) * μ ≤ (T : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ.2 hT0
    linarith

end LaterRankGridSol

theorem solution (n T : ℕ) (hT : 1 ≤ T) (hTn : T < n)
    (μ δ x : ℝ) (hμ : 0 < μ ∧ μ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (hx : 0 ≤ x) :
    (∑ j ∈ Finset.Icc (T+1) n,
      if penalty n j μ δ ≤ x then 1 - penalty n j μ δ else 0) / ((n-T : ℕ) : ℝ) ≤
      μ * positivePart (x - penalty n T μ δ) := by
  have hTn' : (T : ℝ) < (n : ℝ) := by exact_mod_cast hTn
  have hcast : ((n - T : ℕ) : ℝ) = (n : ℝ) - (T : ℝ) := Nat.cast_sub hTn.le
  have hpos : (0 : ℝ) < (n : ℝ) - (T : ℝ) := by linarith
  have hK : 0 ≤ ((n : ℝ) - (T : ℝ)) * μ := mul_nonneg hpos.le hμ.1.le
  have hpp : 0 ≤ positivePart (x - penalty n T μ δ) := le_max_right _ _
  have hpp' : x - penalty n T μ δ ≤ positivePart (x - penalty n T μ δ) := le_max_left _ _
  -- the two-part invariant, by induction on the upper end `m ≥ T` of the range
  have key : ∀ m : ℕ, T ≤ m →
      (∑ j ∈ Finset.Icc (T+1) m,
          if penalty n j μ δ ≤ x then 1 - penalty n j μ δ else 0) ≤
        ((n : ℝ) - (T : ℝ)) * μ * positivePart (x - penalty n T μ δ) ∧
      (penalty n m μ δ ≤ x →
        (∑ j ∈ Finset.Icc (T+1) m,
          if penalty n j μ δ ≤ x then 1 - penalty n j μ δ else 0) ≤
        ((n : ℝ) - (T : ℝ)) * μ * (penalty n m μ δ - penalty n T μ δ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      -- empty range
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      refine ⟨mul_nonneg hK hpp, fun _ => ?_⟩
      rw [sub_self, mul_zero]
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases hle : penalty n (m + 1) μ δ ≤ x
      · -- the new rank is counted; then so is rank `m`, and the sum telescopes
        have hle' : penalty n m μ δ ≤ x :=
          (LaterRankGridSol.penalty_le_succ n m μ δ hμ.1).trans hle
        have hs := LaterRankGridSol.step n T m hTn hm μ δ hμ hδ.1
        have h2 : (∑ j ∈ Finset.Icc (T+1) m,
            if penalty n j μ δ ≤ x then 1 - penalty n j μ δ else 0) +
            (if penalty n (m + 1) μ δ ≤ x then 1 - penalty n (m + 1) μ δ else 0) ≤
            ((n : ℝ) - (T : ℝ)) * μ * (penalty n (m + 1) μ δ - penalty n T μ δ) := by
          rw [if_pos hle]
          have := ih2 hle'
          linarith
        refine ⟨h2.trans ?_, fun _ => h2⟩
        exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hle _).trans hpp') hK
      · -- the new rank is not counted: the sum does not change
        rw [if_neg hle, add_zero]
        exact ⟨ih1, fun h => absurd h hle⟩
  have hfin := (key n hTn.le).1
  rw [hcast, div_le_iff₀ hpos]
  calc (∑ j ∈ Finset.Icc (T+1) n,
          if penalty n j μ δ ≤ x then 1 - penalty n j μ δ else 0)
      ≤ ((n : ℝ) - (T : ℝ)) * μ * positivePart (x - penalty n T μ δ) := hfin
    _ = μ * positivePart (x - penalty n T μ δ) * ((n : ℝ) - (T : ℝ)) := by ring
