-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:25:07.042137+00:00
-- url     : https://prove2.me/submissions/956f4579-6012-437f-9420-16b4df3dd47d

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private noncomputable def lurothStep (y : ℝ) : ℕ × ℝ :=
  let d := Nat.floor (1 / y) + 1
  (d, (d : ℝ) * ((d : ℝ) - 1) * (y - 1 / (d : ℝ)))

private noncomputable def lurothIter (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => (lurothStep (lurothIter y n)).2

private noncomputable def lurothDigit (y : ℝ) (n : ℕ) : ℕ :=
  (lurothStep (lurothIter y n)).1

theorem solution :
    Set.Ioc (diameter 2) (1 + diameter 2) ⊆ setSum (upperDigitSet 2) (lowerDigitSet 2) := by
  have hdiam : diameter 2 = 1 := by
    unfold diameter
    norm_num
  rw [hdiam]
  intro z hz
  have h1_mem : (1 : ℝ) ∈ upperDigitSet 2 := by
    refine ⟨fun _ => 2, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    unfold lurothValue
    have hterm : ∀ i : ℕ, ((2 : ℝ) * ∏ j ∈ Finset.range i, (2 : ℝ) * ((2 : ℝ) - 1))⁻¹ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
      intro i
      have hprod : ∏ j ∈ Finset.range i, (2 : ℝ) * ((2 : ℝ) - 1) = (2 : ℝ) ^ i := by
        norm_num [Finset.prod_const]
      rw [hprod, mul_inv, inv_pow]
    push_cast
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨1, h1_mem, z - 1, ?_, by ring⟩
  have hy : z - 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set y : ℝ := z - 1
  have hstep_props : ∀ u : ℝ, 0 < u → u ≤ 1 →
      2 ≤ (lurothStep u).1 ∧
      0 < (lurothStep u).2 ∧ (lurothStep u).2 ≤ 1 ∧
      u = ((lurothStep u).1 : ℝ)⁻¹ + (((lurothStep u).1 : ℝ) * (((lurothStep u).1 : ℝ) - 1))⁻¹ * (lurothStep u).2 := by
    intro u hu0 hu1
    unfold lurothStep
    dsimp only
    set n := Nat.floor (1 / u)
    have h1u : 1 ≤ 1 / u := (one_le_div hu0).mpr hu1
    have hn_ge1 : 1 ≤ n := Nat.le_floor (by simpa using h1u)
    have hd_ge2 : 2 ≤ n + 1 := by omega
    have hn_le : (n : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
    have hlt_d : 1 / u < ((n + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (1 / u)
    have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hd1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd_ge2
      linarith
    have hy_gt : 1 / ((n + 1 : ℕ) : ℝ) < u := (div_lt_iff₀ hd_pos).mpr (by
      have := (div_lt_iff₀ hu0).mp hlt_d
      linarith)
    have hy_le : u ≤ 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
      have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [hsub, le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      linarith [(le_div_iff₀ hu0).mp hn_le]
    refine ⟨hd_ge2, mul_pos (mul_pos hd_pos hd1_pos) (by linarith), ?_, ?_⟩
    · calc ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (u - 1 / ((n + 1 : ℕ) : ℝ))
        _ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * (1 / (((n + 1 : ℕ) : ℝ) - 1) - 1 / ((n + 1 : ℕ) : ℝ)) := by
            gcongr
        _ = 1 := by
            have hd_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
            have hd1_ne : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := hd1_pos.ne'
            field_simp
            ring
    · have hd_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
      have hd1_ne : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      field_simp
      ring
  have hiter_props : ∀ n : ℕ, 0 < lurothIter y n ∧ lurothIter y n ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨hy.1, hy.2⟩
    | succ m ih =>
      have hs := hstep_props (lurothIter y m) ih.1 ih.2
      exact ⟨hs.2.1, hs.2.2.1⟩
  have hd_ge2 : ∀ n : ℕ, 2 ≤ lurothDigit y n := by
    intro n
    have hi := hiter_props n
    exact (hstep_props (lurothIter y n) hi.1 hi.2).1
  refine ⟨lurothDigit y, fun i => ⟨hd_ge2 i, hd_ge2 i⟩, ?_⟩
  unfold lurothValue
  let term : ℕ → ℝ := fun i =>
    ((lurothDigit y i : ℝ) * ∏ j ∈ Finset.range i, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1))⁻¹
  let prefProd : ℕ → ℝ := fun n =>
    (∏ j ∈ Finset.range n, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1))⁻¹
  have hpartial : ∀ n : ℕ, y = (∑ i ∈ Finset.range n, term i) + prefProd n * lurothIter y n := by
    intro n
    induction n with
    | zero =>
      simp [prefProd, lurothIter]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hi := hiter_props m
      have hrec := (hstep_props (lurothIter y m) hi.1 hi.2).2.2.2
      have hprod_ne : (∏ j ∈ Finset.range m, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        have hj : (2 : ℝ) ≤ (lurothDigit y j : ℝ) := by exact_mod_cast hd_ge2 j
        nlinarith
      have hstep_eq : prefProd m * lurothIter y m = term m + prefProd (m + 1) * lurothIter y (m + 1) := by
        change prefProd m * lurothIter y m =
          term m + prefProd (m + 1) * (lurothStep (lurothIter y m)).2
        conv_lhs => rw [hrec]
        dsimp [term, prefProd, lurothDigit]
        rw [Finset.prod_range_succ]
        have hdm_ne : ((lurothStep (lurothIter y m)).1 : ℝ) ≠ 0 := by
          have : (2 : ℝ) ≤ ((lurothStep (lurothIter y m)).1 : ℝ) := by exact_mod_cast (hstep_props _ hi.1 hi.2).1
          linarith
        have hdm1_ne : ((lurothStep (lurothIter y m)).1 : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ ((lurothStep (lurothIter y m)).1 : ℝ) := by exact_mod_cast (hstep_props _ hi.1 hi.2).1
          linarith
        field_simp
      linarith [ih, hstep_eq]
  have hprod_ge : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ∏ j ∈ Finset.range n, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hm : (2 : ℝ) ≤ (lurothDigit y m : ℝ) := by exact_mod_cast hd_ge2 m
      have hm2 : (2 : ℝ) ≤ (lurothDigit y m : ℝ) * ((lurothDigit y m : ℝ) - 1) := by nlinarith
      exact mul_le_mul ih hm2 (by norm_num) (le_trans (by positivity) ih)
  have hrem_tendsto : Filter.Tendsto (fun n => prefProd n * lurothIter y n) Filter.atTop (nhds 0) := by
    have hbd : ∀ n : ℕ, 0 ≤ prefProd n * lurothIter y n ∧ prefProd n * lurothIter y n ≤ ((2 : ℝ)⁻¹) ^ n := by
      intro n
      have hp_pos : 0 < ∏ j ∈ Finset.range n, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1) :=
        lt_of_lt_of_le (by positivity) (hprod_ge n)
      have hi := hiter_props n
      refine ⟨mul_nonneg (inv_nonneg.mpr hp_pos.le) hi.1.le, ?_⟩
      calc prefProd n * lurothIter y n
        _ ≤ prefProd n * 1 := mul_le_mul_of_nonneg_left hi.2 (inv_nonneg.mpr hp_pos.le)
        _ = (∏ j ∈ Finset.range n, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1))⁻¹ := mul_one _
        _ ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) (hprod_ge n)
        _ = ((2 : ℝ)⁻¹) ^ n := (inv_pow _ n).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n => (hbd n).1) (fun n => (hbd n).2)
  have hsum_tendsto : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, term i) Filter.atTop (nhds y) := by
    have hsub : (fun n => y - prefProd n * lurothIter y n) = (fun n => ∑ i ∈ Finset.range n, term i) := by
      ext n
      linarith [hpartial n]
    rw [← hsub]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  have hterm_nonneg : ∀ i, 0 ≤ term i := by
    intro i
    have hi : (2 : ℝ) ≤ (lurothDigit y i : ℝ) := by exact_mod_cast hd_ge2 i
    have hp : 0 < ∏ j ∈ Finset.range i, (lurothDigit y j : ℝ) * ((lurothDigit y j : ℝ) - 1) :=
      lt_of_lt_of_le (by positivity) (hprod_ge i)
    exact inv_nonneg.mpr (mul_pos (by linarith) hp).le
  exact (hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg y).mpr hsum_tendsto |>.tsum_eq.symm
