-- Prove2me | solution 1 for GRH.nonprincipal_prime_slope_positive_and_negative_parts_diverge
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:25:29.640268+00:00
-- url     : https://prove2.me/submissions/760c3acf-2000-4014-9a90-2ebcf810b4c5

import Mathlib

open Finset ArithmeticFunction Filter

private lemma positive_prime_class {q : ℕ} [NeZero q] (v : ZMod q → ℝ) (a : ZMod q)
    (ha : IsUnit a) (hv : 0 < v a) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N,
      max (if n.Prime then Real.log n * v (n : ZMod q) / n else 0) 0) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => le_max_right _ _)).mp
  intro hs
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
  apply (hs.mul_left (v a)⁻¹).of_nonneg_of_le
  · intro n
    have h := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    split_ifs <;> positivity
  · intro n
    by_cases hp : n.Prime
    · by_cases hm : (n : ZMod q) = a
      · have hn : (0:ℝ) < n := by exact_mod_cast hp.pos
        have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_le)
        have hprod : 0 ≤ Real.log n * v a / n := by positivity
        simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator, Set.mem_ofPred_eq, hm, vonMangoldt_apply_prime hp, max_eq_left hprod]
        field_simp; exact le_rfl
      · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator, Set.mem_ofPred_eq, hm, zero_div]
        exact mul_nonneg (inv_nonneg.mpr hv.le) (le_max_right _ _)
    · simp [hp]

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let a : ℕ → ℝ := fun n => if n.Prime then Real.log n * (χ (n : ZMod q)).re / n else 0
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N, max (a n) 0) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N, max (-(a n)) 0) Filter.atTop Filter.atTop := by
  have hzero : (∑ x : ZMod q, (χ x).re) = 0 := by
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one hχ)
  have hex : ∃ x : ZMod q, (χ x).re < 0 := by
    by_contra! hnon
    have hpos : 0 < ∑ x : ZMod q, (χ x).re := sum_pos' (fun i _ => hnon i)
      ⟨1, mem_univ _, by simp⟩
    linarith
  obtain ⟨x,hx⟩ := hex
  have hunit : IsUnit x := by
    by_contra hn
    simp [χ.map_nonunit hn] at hx
  constructor
  · exact positive_prime_class (fun x => (χ x).re) 1 isUnit_one (by simp)
  · have h := positive_prime_class (fun x => -(χ x).re) x hunit (neg_pos.mpr hx)
    have compare (n : ℕ) : (if n.Prime then Real.log n * -(χ (n:ZMod q)).re / n else 0) =
        -(if n.Prime then Real.log n * (χ (n:ZMod q)).re / n else 0) := by
      by_cases hp : n.Prime <;> simp [hp, neg_div]
    simpa only [compare] using h
