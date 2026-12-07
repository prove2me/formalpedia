-- Prove2me | solution 1 for UnbiasedTimeAvg.eq_3_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:03:56.725655+00:00
-- url     : https://prove2.me/submissions/efda327b-578e-4fbc-b986-3b92bd501cb6

import Mathlib
import Definitions.hex_d9.hex_cf.Def_UnbiasedTimeAvg_A1Sequence
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_d1.hex_f2.Def_UnbiasedTimeAvg_levelProb

open Filter Topology UnbiasedTimeAvg

private lemma nuBar_pos {ν : ℕ → ℝ} (hν : A1Sequence ν) (j : ℕ) : 0 < nuBar ν j := by
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + j) / (((i + j : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff j).mpr hν.summable_sqrt
  exact hsum.tsum_pos (fun i => Real.sqrt_nonneg _) 0 (Real.sqrt_pos.mpr (div_pos (hν.pos _) (by positivity)))

private lemma nuBar_strictAnti {ν : ℕ → ℝ} (hν : A1Sequence ν) : StrictAnti (nuBar ν) := by
  intro m n hmn
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff m).mpr hν.summable_sqrt
  have hsplit := hsum.sum_add_tsum_nat_add (n - m)
  have htail : (∑' i : ℕ, Real.sqrt (ν (i + (n - m) + m) / (((i + (n - m) + m : ℕ) : ℝ) + 1))) =
      ∑' i : ℕ, Real.sqrt (ν (i + n) / (((i + n : ℕ) : ℝ) + 1)) := by
    congr 1
    ext i
    have hi : i + (n - m) + m = i + n := by omega
    rw [hi]
  have hfin_pos : 0 < ∑ i ∈ Finset.range (n - m),
      Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1)) := by
    apply Finset.sum_pos
    · intro i _
      exact Real.sqrt_pos.mpr (div_pos (hν.pos _) (by positivity))
    · exact Finset.nonempty_range_iff.mpr (by omega)
  linarith

private lemma tendsto_nuBar_zero {ν : ℕ → ℝ} (hν : A1Sequence ν) :
    Tendsto (nuBar ν) atTop (𝓝 0) := by
  have hsum := hν.summable_sqrt
  have hpartial := hsum.hasSum.tendsto_sum_nat
  have heq : ∀ n : ℕ, nuBar ν n =
      (∑' i : ℕ, Real.sqrt (ν i / ((i : ℝ) + 1))) -
        ∑ i ∈ Finset.range n, Real.sqrt (ν i / ((i : ℝ) + 1)) := by
    intro n
    unfold nuBar
    have hsplit := hsum.sum_add_tsum_nat_add n
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (∑' i : ℕ, Real.sqrt (ν i / ((i : ℝ) + 1))) -
        ∑ i ∈ Finset.range n, Real.sqrt (ν i / ((i : ℝ) + 1))) atTop
      (𝓝 ((∑' i : ℕ, Real.sqrt (ν i / ((i : ℝ) + 1))) -
        (∑' i : ℕ, Real.sqrt (ν i / ((i : ℝ) + 1))))) :=
    tendsto_const_nhds.sub hpartial
  rw [sub_self] at hlim
  exact hlim.congr (fun n => (heq n).symm)

theorem solution {ν : ℕ → ℝ} (hν : A1Sequence ν) (k : ℕ) (hk : 1 ≤ k) :
    (∀ l, 0 < levelProb ν k l) ∧
    HasSum (fun j : ℕ => (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / nuBar ν k) 1 ∧
    HasSum (fun j : ℕ => (2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2)) 1 ∧
    ∑' j : ℕ, levelProb ν k (j + 2) ≤ 1 / 4 ∧
    1 / 4 ≤ levelProb ν k 1 ∧ 1 / 2 ≤ levelProb ν k 0 ∧
    HasSum (levelProb ν k) 1 := by
  have hnuBar_k_pos : 0 < nuBar ν k := nuBar_pos hν k
  have hstrict : StrictAnti (nuBar ν) := nuBar_strictAnti hν
  have hdiff_pos : ∀ j : ℕ, 0 < nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1)) := by
    intro j
    have hlt : k * 2 ^ j < k * 2 ^ (j + 1) := by
      have h1 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
    linarith [hstrict hlt]
  have htele : HasSum (fun j : ℕ => nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) (nuBar ν k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (hdiff_pos j).le)]
    have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) = nuBar ν k - nuBar ν (k * 2 ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hidx : Tendsto (fun n : ℕ => k * 2 ^ n) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun n hn => ?_⟩
      have h1 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ k * 2 ^ n := Nat.le_mul_of_pos_left (2 ^ n) (by omega)
      omega
    have htail : Tendsto (fun n : ℕ => nuBar ν (k * 2 ^ n)) atTop (𝓝 0) :=
      (tendsto_nuBar_zero hν).comp hidx
    have hlim : Tendsto (fun n : ℕ => nuBar ν k - nuBar ν (k * 2 ^ n)) atTop (𝓝 (nuBar ν k - 0)) :=
      tendsto_const_nhds.sub htail
    rw [sub_zero] at hlim
    exact hlim.congr (fun n => (hpart n).symm)
  have hsum2 : HasSum (fun j : ℕ =>
      (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / nuBar ν k) 1 := by
    have h := htele.div_const (nuBar ν k)
    rwa [div_self hnuBar_k_pos.ne'] at h
  have h2j_eq : ∀ j : ℕ, (2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2) =
      (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / nuBar ν k := by
    intro j
    simp only [levelProb]
    have h2pos : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
    field_simp [h2pos, hnuBar_k_pos.ne']
  have hsum3 : HasSum (fun j : ℕ => (2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2)) 1 := by
    simpa only [h2j_eq] using hsum2
  have htail_pos : ∀ j : ℕ, 0 < levelProb ν k (j + 2) := by
    intro j
    simp only [levelProb]
    exact div_pos (hdiff_pos j) (mul_pos (by positivity) hnuBar_k_pos)
  have htail_le_term : ∀ j : ℕ, levelProb ν k (j + 2) ≤
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2)) := by
    intro j
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (j + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hp := (htail_pos j).le
    nlinarith
  have htail_summable : Summable (fun j : ℕ => levelProb ν k (j + 2)) :=
    Summable.of_nonneg_of_le (fun j => (htail_pos j).le) htail_le_term
      (hsum3.summable.mul_left (1 / 4 : ℝ))
  have htail_le : ∑' j : ℕ, levelProb ν k (j + 2) ≤ 1 / 4 := by
    calc ∑' j : ℕ, levelProb ν k (j + 2)
        ≤ ∑' j : ℕ, (1 / 4 : ℝ) * ((2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2)) :=
          htail_summable.tsum_le_tsum htail_le_term (hsum3.summable.mul_left (1 / 4 : ℝ))
      _ = (1 / 4 : ℝ) * ∑' j : ℕ, (2 : ℝ) ^ (j + 2) * levelProb ν k (j + 2) := tsum_mul_left
      _ = (1 / 4 : ℝ) * 1 := by rw [hsum3.tsum_eq]
      _ = 1 / 4 := by ring
  have hp1_ge : 1 / 4 ≤ levelProb ν k 1 := by
    change 1 / 4 ≤ (1 - ∑' j : ℕ, levelProb ν k (j + 2)) / 3
    linarith
  have hp0_ge : 1 / 2 ≤ levelProb ν k 0 := by
    have h0 : levelProb ν k 0 = 2 * levelProb ν k 1 := rfl
    linarith
  have hp_pos : ∀ l : ℕ, 0 < levelProb ν k l := by
    intro l
    match l with
    | 0 => linarith
    | 1 => linarith
    | j + 2 => exact htail_pos j
  have hsum_all : HasSum (levelProb ν k) 1 := by
    rw [← hasSum_nat_add_iff' 2]
    have hS : ∑ i ∈ Finset.range 2, levelProb ν k i =
        1 - ∑' j : ℕ, levelProb ν k (j + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : levelProb ν k 0 = 2 * levelProb ν k 1 := rfl
      have h1 : levelProb ν k 1 = (1 - ∑' j : ℕ, levelProb ν k (j + 2)) / 3 := rfl
      linarith
    rw [hS, sub_sub_cancel]
    exact htail_summable.hasSum
  exact ⟨hp_pos, hsum2, hsum3, htail_le, hp1_ge, hp0_ge, hsum_all⟩
